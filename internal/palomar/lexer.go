package palomar

import (
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode"
)

var (
	reNegLeanName        = regexp.MustCompile(`(?i)(?:^neg_.*|(?:_?neg|negative))\.lean$`)
	reLeanNamespaceDecl  = regexp.MustCompile(`^\s*namespace\s+([A-Za-z0-9_'.]+)`)
	reLeanSectionDecl    = regexp.MustCompile(`^\s*section(?:\s+([A-Za-z0-9_'.]+))?\s*$`)
	reLeanEndDecl        = regexp.MustCompile(`^\s*end(?:\s+([A-Za-z0-9_'.]+))?\s*$`)
	reLeanPublicThmDecl  = regexp.MustCompile(`^\s*(private\s+)?(?:protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)`)
	reLeanDeclThm        = regexp.MustCompile(`(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+[A-Za-z0-9_'.]+`)
	reLeanPrintAxioms    = regexp.MustCompile(`(?m)^\s*(?:#guard_msgs(?:\s*\([^)\n]*\))?\s+in\s+)?#print\s+axioms\s+([A-Za-z0-9_'.]+)`)
	reLeanProofEscape    = regexp.MustCompile(`\b(?:sorry|admit|sorryAx|native_decide|Lean\.ofReduceBool|Lean\.trustCompiler|debug\.skipKernelTC|axiom)\b|\b(?:apply|exact)\?`)
	reLeanTrustedAttrEsc = regexp.MustCompile(`@\[[^\]]*\b(?:implemented_by|extern)\b`)
	reLeanRuntimeUnsafe  = regexp.MustCompile(`\b(?:unsafe|implemented_by|extern)\b`)
	reLeanImportLine     = regexp.MustCompile(`(?m)(?:^|;)\s*(?:(?:public|meta|private)\s+)*import(?:\s+all)?\s+([^\r\n]+)`)
)

// IsNegativeLeanFile reports whether a Lean filename follows negative-control naming conventions.
func IsNegativeLeanFile(name string) bool {
	return reNegLeanName.MatchString(name)
}

func shouldSkipAuditDir(name string) bool {
	switch strings.ToLower(name) {
	case ".git", ".lake", ".venv", "node_modules", "target", "build", "third_party", "__pycache__":
		return true
	default:
		return false
	}
}

func isIdentChar(c byte) bool {
	return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_'
}

// DedupStrings removes duplicate and whitespace-only entries while preserving order.
func DedupStrings(in []string) []string {
	if len(in) == 0 {
		return nil
	}
	seen := make(map[string]struct{}, len(in))
	out := make([]string, 0, len(in))
	for _, s := range in {
		s = strings.TrimFunc(s, unicode.IsSpace)
		if s == "" {
			continue
		}
		if _, ok := seen[s]; !ok {
			seen[s] = struct{}{}
			out = append(out, s)
		}
	}
	return out
}

// StripLeanSource removes nested block comments (/- ... -/), line comments (-- ...),
// raw strings (r#"..."#), regular/interpolated strings ("...", s!"..."), guillemet
// identifiers («...»), and quoted Name literals (`foo) while preserving newlines
// so line-anchored declaration regexes remain accurate.
func StripLeanSource(src string) string {
	var b strings.Builder
	b.Grow(len(src))
	n := len(src)
	i := 0
	commentDepth := 0

	for i < n {
		if commentDepth > 0 {
			if i+1 < n && src[i] == '/' && src[i+1] == '-' {
				commentDepth++
				i += 2
				continue
			}
			if i+1 < n && src[i] == '-' && src[i+1] == '/' {
				commentDepth--
				i += 2
				continue
			}
			if src[i] == '\n' {
				b.WriteByte('\n')
			}
			i++
			continue
		}

		// Start of block comment /-
		if i+1 < n && src[i] == '/' && src[i+1] == '-' {
			commentDepth = 1
			i += 2
			continue
		}

		// Line comment --
		if i+1 < n && src[i] == '-' && src[i+1] == '-' {
			for i < n && src[i] != '\n' {
				i++
			}
			continue
		}

		// Lean 4 raw string literal: r#"..."# (with k >= 1 hashes)
		if src[i] == 'r' && i+2 < n && src[i+1] == '#' {
			if i == 0 || !isIdentChar(src[i-1]) {
				j := i + 1
				hashes := 0
				for j < n && src[j] == '#' {
					hashes++
					j++
				}
				if j < n && src[j] == '"' {
					j++
					b.WriteByte(' ')
					for j < n {
						if src[j] == '\n' {
							b.WriteByte('\n')
						}
						if src[j] == '"' {
							k := j + 1
							matched := 0
							for matched < hashes && k < n && src[k] == '#' {
								matched++
								k++
							}
							if matched == hashes {
								j = k
								break
							}
						}
						j++
					}
					i = j
					continue
				}
			}
		}

		// Standard or interpolated string literal "..."
		if src[i] == '"' {
			i++
			b.WriteByte(' ')
			for i < n {
				if src[i] == '\\' && i+1 < n {
					if src[i+1] == '\n' {
						b.WriteByte('\n')
					}
					i += 2
					continue
				}
				if src[i] == '\n' {
					b.WriteByte('\n')
				}
				if src[i] == '"' {
					i++
					break
				}
				i++
			}
			continue
		}

		// Guillemet-escaped identifier «...» (UTF-8: 0xC2 0xAB ... 0xC2 0xBB)
		if i+1 < n && src[i] == 0xC2 && src[i+1] == 0xAB {
			i += 2
			b.WriteByte(' ')
			for i < n {
				if src[i] == '\n' {
					b.WriteByte('\n')
				}
				if i+1 < n && src[i] == 0xC2 && src[i+1] == 0xBB {
					i += 2
					break
				}
				i++
			}
			continue
		}

		// Quoted Lean Name literal (`foo or ``foo.bar)
		if src[i] == '`' {
			for i < n && src[i] == '`' {
				i++
			}
			for i < n && (isIdentChar(src[i]) || src[i] == '.' || src[i] == '\'') {
				i++
			}
			b.WriteByte(' ')
			continue
		}

		b.WriteByte(src[i])
		i++
	}
	return b.String()
}

// StripLeanCommentsOnly strips Lean line (-- ...) and nested block (/- ... -/)
// comments while preserving newlines and guillemet-escaped identifiers.
func StripLeanCommentsOnly(src string) string {
	var b strings.Builder
	b.Grow(len(src))
	n := len(src)
	i := 0
	commentDepth := 0
	for i < n {
		if commentDepth > 0 {
			if i+1 < n && src[i] == '/' && src[i+1] == '-' {
				commentDepth++
				i += 2
				continue
			}
			if i+1 < n && src[i] == '-' && src[i+1] == '/' {
				commentDepth--
				if commentDepth == 0 {
					b.WriteByte(' ')
				}
				i += 2
				continue
			}
			if src[i] == '\n' {
				b.WriteByte('\n')
			}
			i++
			continue
		}
		if i+1 < n && src[i] == '/' && src[i+1] == '-' {
			commentDepth = 1
			i += 2
			continue
		}
		if i+1 < n && src[i] == '-' && src[i+1] == '-' {
			for i < n && src[i] != '\n' {
				i++
			}
			continue
		}
		b.WriteByte(src[i])
		i++
	}
	return b.String()
}

// StripLeanCommentsAndStrings strips Lean line comments, nested block comments,
// and double-quoted string literals while keeping newlines intact.
func StripLeanCommentsAndStrings(src string) string {
	var b strings.Builder
	b.Grow(len(src))
	n := len(src)
	i := 0
	commentDepth := 0
	inString := false
	for i < n {
		if commentDepth > 0 {
			if i+1 < n && src[i] == '/' && src[i+1] == '-' {
				commentDepth++
				i += 2
				continue
			}
			if i+1 < n && src[i] == '-' && src[i+1] == '/' {
				commentDepth--
				if commentDepth == 0 {
					b.WriteByte(' ')
				}
				i += 2
				continue
			}
			if src[i] == '\n' {
				b.WriteByte('\n')
			}
			i++
			continue
		}
		if inString {
			if src[i] == '\\' && i+1 < n {
				if src[i+1] == '\n' {
					b.WriteByte('\n')
				}
				i += 2
				continue
			}
			if src[i] == '"' {
				inString = false
				b.WriteByte(' ')
				i++
				continue
			}
			if src[i] == '\n' {
				b.WriteByte('\n')
			}
			i++
			continue
		}
		if i+1 < n && src[i] == '/' && src[i+1] == '-' {
			commentDepth = 1
			i += 2
			continue
		}
		if i+1 < n && src[i] == '-' && src[i+1] == '-' {
			for i < n && src[i] != '\n' {
				i++
			}
			continue
		}
		if src[i] == '"' {
			inString = true
			b.WriteByte(' ')
			i++
			continue
		}
		b.WriteByte(src[i])
		i++
	}
	return b.String()
}

type leanScopeFrame struct {
	isNamespace bool
	segs        []string
}

// ExtractQualifiedLeanTheorems parses comment/string-stripped Lean source and
// returns fully-qualified non-private theorem/lemma names.
func ExtractQualifiedLeanTheorems(cleanSrc string) []string {
	var stack []leanScopeFrame
	var out []string
	seen := make(map[string]struct{})

	lines := strings.Split(strings.ReplaceAll(cleanSrc, "\r\n", "\n"), "\n")
	for _, ln := range lines {
		if m := reLeanNamespaceDecl.FindStringSubmatch(ln); len(m) == 2 {
			segs := strings.Split(strings.TrimSpace(m[1]), ".")
			stack = append(stack, leanScopeFrame{isNamespace: true, segs: segs})
			continue
		}
		if m := reLeanSectionDecl.FindStringSubmatch(ln); len(m) >= 1 {
			var segs []string
			if len(m) >= 2 && strings.TrimSpace(m[1]) != "" {
				segs = strings.Split(strings.TrimSpace(m[1]), ".")
			}
			stack = append(stack, leanScopeFrame{isNamespace: false, segs: segs})
			continue
		}
		if m := reLeanEndDecl.FindStringSubmatch(ln); len(m) >= 1 {
			if len(stack) == 0 {
				continue
			}
			endName := ""
			if len(m) >= 2 {
				endName = strings.TrimSpace(m[1])
			}
			if endName == "" {
				stack = stack[:len(stack)-1]
			} else {
				want := strings.Split(endName, ".")
				for len(stack) > 0 && len(want) > 0 {
					top := stack[len(stack)-1]
					if len(top.segs) == 0 {
						stack = stack[:len(stack)-1]
						continue
					}
					if len(top.segs) <= len(want) && slices.Equal(top.segs, want[len(want)-len(top.segs):]) {
						want = want[:len(want)-len(top.segs)]
						stack = stack[:len(stack)-1]
					} else if len(want) < len(top.segs) && slices.Equal(want, top.segs[len(top.segs)-len(want):]) {
						top.segs = top.segs[:len(top.segs)-len(want)]
						stack[len(stack)-1] = top
						want = nil
					} else {
						stack = stack[:len(stack)-1]
						break
					}
				}
			}
			continue
		}
		if m := reLeanPublicThmDecl.FindStringSubmatch(ln); len(m) == 3 {
			if strings.TrimSpace(m[1]) != "" {
				continue
			}
			name := strings.TrimSpace(m[2])
			if name == "" {
				continue
			}
			var prefix []string
			for _, f := range stack {
				if f.isNamespace {
					prefix = append(prefix, f.segs...)
				}
			}
			fq := name
			if len(prefix) > 0 {
				fq = strings.Join(prefix, ".") + "." + name
			}
			if _, dup := seen[fq]; !dup {
				seen[fq] = struct{}{}
				out = append(out, fq)
			}
		}
	}
	return out
}

func containsASCIIFold(s, needle string) bool {
	if len(needle) == 0 || len(s) < len(needle) {
		return false
	}
	n := len(needle)
	for i := 0; i <= len(s)-n; i++ {
		c := s[i]
		if c >= 'A' && c <= 'Z' {
			c += 'a' - 'A'
		}
		if c != needle[0] {
			continue
		}
		match := true
		for j := 1; j < n; j++ {
			cj := s[i+j]
			if cj >= 'A' && cj <= 'Z' {
				cj += 'a' - 'A'
			}
			if cj != needle[j] {
				match = false
				break
			}
		}
		if match {
			return true
		}
	}
	return false
}

func findForbiddenLeanImports(rawSrc string) []string {
	if !containsASCIIFold(rawSrc, "third_party") && !containsASCIIFold(rawSrc, "__pycache__") {
		return nil
	}
	noComments := StripLeanCommentsOnly(rawSrc)
	var hits []string
	checkModSpec := func(modSpec string) {
		for _, seg := range strings.Split(modSpec, ".") {
			norm := strings.ToLower(strings.Trim(seg, "`\"«»"))
			if norm == "third_party" || norm == "__pycache__" {
				hits = append(hits, modSpec)
				break
			}
		}
	}
	for _, m := range reLeanImportLine.FindAllStringSubmatch(noComments, -1) {
		if len(m) < 2 {
			continue
		}
		expanded := strings.ReplaceAll(m[1], ";", " ; ")
		expectMod := true
		for _, tok := range strings.Fields(expanded) {
			if tok == ";" {
				expectMod = false
				continue
			}
			if !expectMod {
				if tok == "import" {
					expectMod = true
				}
				continue
			}
			if tok == "all" {
				continue
			}
			checkModSpec(strings.TrimSpace(tok))
			expectMod = false
		}
	}
	return DedupStrings(hits)
}

// ScanLexicalHygiene scans all Lean 4 source files under repoPath for arXiv:2612.19369
// K-hygiene proof-escape and execution-boundary bypass tokens.
func ScanLexicalHygiene(repoPath string, rep *AuditReport) {
	beforeViols := len(rep.Violations)
	_ = filepath.WalkDir(repoPath, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			if shouldSkipAuditDir(d.Name()) || strings.EqualFold(d.Name(), "neg") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.EqualFold(filepath.Ext(d.Name()), ".lean") {
			return nil
		}
		rep.LeanTotalFiles++
		rel, _ := filepath.Rel(repoPath, p)
		relSlash := filepath.ToSlash(rel)
		raw, readErr := os.ReadFile(p)
		if readErr != nil {
			if !IsNegativeLeanFile(d.Name()) {
				rep.LeanPosFiles++
				rep.Violations = append(rep.Violations, fmt.Sprintf("lexical unreadable lean file %s: %v", relSlash, readErr))
			} else {
				rep.LeanNegFiles++
			}
			return nil
		}
		if fhits := findForbiddenLeanImports(string(raw)); len(fhits) > 0 {
			rep.Violations = append(rep.Violations, fmt.Sprintf("lexical forbidden import of skipped directory %v in %s", fhits, relSlash))
		}
		if IsNegativeLeanFile(d.Name()) {
			rep.LeanNegFiles++
			return nil
		}
		rep.LeanPosFiles++
		clean := StripLeanSource(string(raw))
		thms := len(reLeanDeclThm.FindAllString(clean, -1))
		rep.LeanPosTheorems += thms

		if hits := DedupStrings(reLeanProofEscape.FindAllString(clean, -1)); len(hits) > 0 {
			rep.Violations = append(rep.Violations, fmt.Sprintf("lexical k-hygiene escape token(s) %v in %s", hits, relSlash))
		}
		if attrHits := DedupStrings(reLeanTrustedAttrEsc.FindAllString(clean, -1)); len(attrHits) > 0 {
			rep.Violations = append(rep.Violations, fmt.Sprintf("lexical k-hygiene trusted-boundary attribute %v in %s", attrHits, relSlash))
		}
		if uhits := DedupStrings(reLeanRuntimeUnsafe.FindAllString(clean, -1)); len(uhits) > 0 {
			if thms > 0 {
				rep.Violations = append(rep.Violations, fmt.Sprintf("lexical runtime-unsafe token(s) %v in theorem file %s", uhits, relSlash))
			} else {
				rep.ToolingUnsafeFiles = append(rep.ToolingUnsafeFiles, relSlash)
			}
		}
		return nil
	})
	rep.ToolingUnsafeFiles = DedupStrings(rep.ToolingUnsafeFiles)
	slices.Sort(rep.ToolingUnsafeFiles)
	rep.LeanLexicalClean = len(rep.Violations) == beforeViols
}

package palomar

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
)

const palomarSpecArxivID = "2611.21749"

var (
	validPalomarRelatedRelationships = map[string]struct{}{
		"":            {},
		"builds-on":   {},
		"adapts":      {},
		"independent": {},
		"supersedes":  {},
		"other":       {},
	}
	reSingleLeanIdent    = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_'.]*$`)
	palomarArxivIDRegexp = sync.OnceValue(func() *regexp.Regexp {
		return regexp.MustCompile(`(?i)(?:arXiv:|arxiv\.org/(?:abs|pdf)/)(\d{4}\.\d{4,5})`)
	})
)

// ComputeComparatorHash returns a deterministic SHA-256 hex digest pinning every
// lean-toolchain, lakefile.toml, lakefile.lean, and lake-manifest.json under repoPath.
func ComputeComparatorHash(repoPath string) string {
	var relFiles []string
	_ = filepath.WalkDir(repoPath, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			if shouldSkipAuditDir(d.Name()) {
				return filepath.SkipDir
			}
			return nil
		}
		switch d.Name() {
		case "lean-toolchain", "lakefile.toml", "lakefile.lean", "lake-manifest.json":
			if rel, relErr := filepath.Rel(repoPath, p); relErr == nil {
				relFiles = append(relFiles, filepath.ToSlash(rel))
			}
		}
		return nil
	})
	if len(relFiles) == 0 {
		return ""
	}
	slices.Sort(relFiles)
	h := sha256.New()
	_, _ = h.Write([]byte("comparator-hash-v1\x00"))
	for _, rel := range relFiles {
		raw, err := os.ReadFile(filepath.Join(repoPath, filepath.FromSlash(rel)))
		if err != nil {
			continue
		}
		_, _ = h.Write([]byte(rel))
		_, _ = h.Write([]byte{0})
		_, _ = h.Write(raw)
		_, _ = h.Write([]byte{0})
	}
	return hex.EncodeToString(h.Sum(nil))
}

func isPalomarComparatorJSONPath(repoPath, absPath, lowBase string) bool {
	if !strings.HasSuffix(lowBase, ".json") {
		return false
	}
	switch lowBase {
	case "codemeta.json", ".zenodo.json", "lake-manifest.json":
		return false
	case "comparator.json", "palomar_comparator.json", "palomar-comparator.json":
		return true
	}
	if !strings.Contains(lowBase, "comparator") {
		return false
	}
	rel, err := filepath.Rel(repoPath, absPath)
	if err != nil {
		return false
	}
	parts := strings.Split(strings.ToLower(filepath.ToSlash(rel)), "/")
	if len(parts) >= 2 {
		switch parts[0] {
		case "artifacts", "data", "out":
			return false
		}
	}
	return true
}

type palomarParanoidReceipt struct {
	KernelsPassed []string `json:"kernels_passed"`
}

type palomarComparatorDoc struct {
	SchemaVersion         string                  `json:"schema_version"`
	ComparatorHash        string                  `json:"comparator_hash"`
	FileSHA256            map[string]string       `json:"file_sha256"`
	ParanoidKernelReceipt *palomarParanoidReceipt `json:"paranoid_kernel_receipt"`
}

// ValidatePalomarContract verifies the Palomar submission contract under repoPath:
// lean-toolchain, lakefile.{toml,lean}, lake-manifest.json, Challenge.lean,
// formalization.yaml, and comparator.json (comparator_hash, file_sha256,
// paranoid_kernel_receipt).
func ValidatePalomarContract(repoPath string, requireParanoidReceipt bool, liveKernelsPassed []string) *ContractReport {
	var hasToolchain, hasLakefile, hasLakeManifest, hasChallenge, hasFormalizationYAML, hasComparatorJSON bool
	var formalizationPaths []string
	var comparatorPaths []string

	_ = filepath.WalkDir(repoPath, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			if shouldSkipAuditDir(d.Name()) {
				return filepath.SkipDir
			}
			return nil
		}
		base := d.Name()
		low := strings.ToLower(base)
		switch base {
		case "lean-toolchain":
			hasToolchain = true
		case "lakefile.toml", "lakefile.lean":
			hasLakefile = true
		case "lake-manifest.json":
			hasLakeManifest = true
		case "Challenge.lean":
			hasChallenge = true
		case "formalization.yaml", "formalization.yml":
			hasFormalizationYAML = true
			formalizationPaths = append(formalizationPaths, p)
		default:
			if isPalomarComparatorJSONPath(repoPath, p, low) {
				hasComparatorJSON = true
				comparatorPaths = append(comparatorPaths, p)
			}
		}
		return nil
	})

	var missing []string
	if !hasToolchain {
		missing = append(missing, "lean-toolchain")
	}
	if !hasLakefile {
		missing = append(missing, "lakefile.toml/lakefile.lean")
	}
	if !hasLakeManifest {
		missing = append(missing, "lake-manifest.json")
	}
	if !hasChallenge {
		missing = append(missing, "Challenge.lean")
	}
	if !hasFormalizationYAML {
		missing = append(missing, "formalization.yaml")
	}
	if !hasComparatorJSON {
		missing = append(missing, "comparator.json")
	}

	slices.Sort(comparatorPaths)
	slices.Sort(formalizationPaths)
	var semanticViolations []string
	for _, cp := range comparatorPaths {
		semanticViolations = append(semanticViolations, validatePalomarComparatorJSON(repoPath, cp, requireParanoidReceipt, liveKernelsPassed)...)
	}
	for _, fp := range formalizationPaths {
		semanticViolations = append(semanticViolations, validatePalomarFormalizationYAML(repoPath, fp)...)
	}

	cr := &ContractReport{
		Checked: true,
		Ready:   len(missing) == 0 && len(semanticViolations) == 0,
	}
	isLakeChallengeRepo := hasLakefile && hasChallenge
	if len(missing) > 0 {
		if isLakeChallengeRepo {
			cr.Missing = missing
			for _, item := range missing {
				cr.Violations = append(cr.Violations, fmt.Sprintf("contract missing required artifact: %s", item))
			}
		} else {
			cr.Advisories = missing
		}
	}
	if len(semanticViolations) > 0 {
		cr.Violations = append(cr.Violations, semanticViolations...)
	}
	return cr
}

func validatePalomarComparatorJSON(repoPath, compPath string, requireParanoidReceipt bool, liveKernelsPassed []string) []string {
	relComp, err := filepath.Rel(repoPath, compPath)
	if err != nil {
		relComp = filepath.Base(compPath)
	}
	relComp = filepath.ToSlash(relComp)

	raw, err := os.ReadFile(compPath)
	if err != nil {
		return []string{fmt.Sprintf("contract comparator.json unreadable (%s): %v", relComp, err)}
	}
	var doc palomarComparatorDoc
	if err := json.Unmarshal(raw, &doc); err != nil {
		return []string{fmt.Sprintf("contract comparator.json invalid JSON (%s): %v", relComp, err)}
	}

	var violations []string
	actual := ComputeComparatorHash(repoPath)
	if recorded := strings.TrimSpace(doc.ComparatorHash); recorded != "" {
		if actual != "" && !strings.EqualFold(recorded, actual) {
			violations = append(violations, fmt.Sprintf(
				"contract comparator.json comparator_hash mismatch in %s: recorded=%s actual=%s",
				relComp, recorded, actual,
			))
		}
	} else if actual != "" {
		violations = append(violations, fmt.Sprintf(
			"contract comparator.json missing comparator_hash in %s (expected=%s)",
			relComp, actual,
		))
	}

	if requireParanoidReceipt && (doc.ParanoidKernelReceipt == nil || len(doc.ParanoidKernelReceipt.KernelsPassed) == 0) {
		hint := ""
		if len(liveKernelsPassed) > 0 {
			hint = fmt.Sprintf(" (live kernels_passed=%v)", liveKernelsPassed)
		}
		violations = append(violations, fmt.Sprintf(
			"contract comparator.json missing paranoid_kernel_receipt.kernels_passed in %s%s",
			relComp, hint,
		))
	} else if requireParanoidReceipt && len(liveKernelsPassed) > 0 {
		var unverified []string
		for _, claimed := range doc.ParanoidKernelReceipt.KernelsPassed {
			if !slices.Contains(liveKernelsPassed, claimed) {
				unverified = append(unverified, claimed)
			}
		}
		if len(unverified) > 0 {
			violations = append(violations, fmt.Sprintf(
				"contract comparator.json claims kernels not in live paranoid replay in %s: unverified=%v live=%v",
				relComp, unverified, liveKernelsPassed,
			))
		}
	}

	if len(doc.FileSHA256) > 0 {
		keys := make([]string, 0, len(doc.FileSHA256))
		for k := range doc.FileSHA256 {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, relFile := range keys {
			wantHash := strings.TrimSpace(doc.FileSHA256[relFile])
			cleanRel := filepath.ToSlash(filepath.Clean(filepath.FromSlash(strings.TrimSpace(relFile))))
			if cleanRel == "" || cleanRel == "." || strings.HasPrefix(cleanRel, "../") || cleanRel == ".." || filepath.IsAbs(relFile) {
				violations = append(violations, fmt.Sprintf(
					"contract comparator.json invalid file_sha256 path in %s: %q",
					relComp, relFile,
				))
				continue
			}
			fullPath := filepath.Join(repoPath, filepath.FromSlash(cleanRel))
			data, rErr := os.ReadFile(fullPath)
			if rErr != nil {
				violations = append(violations, fmt.Sprintf(
					"contract comparator.json file_sha256 target missing in %s: %s",
					relComp, relFile,
				))
				continue
			}
			sum := sha256.Sum256(data)
			actualHex := hex.EncodeToString(sum[:])
			if !strings.EqualFold(wantHash, actualHex) {
				violations = append(violations, fmt.Sprintf(
					"contract comparator.json file_sha256 mismatch in %s for %s: recorded=%s actual=%s",
					relComp, relFile, wantHash, actualHex,
				))
			}
		}
	}

	return violations
}

func validatePalomarFormalizationYAML(repoPath, yamlPath string) []string {
	relYAML, err := filepath.Rel(repoPath, yamlPath)
	if err != nil {
		relYAML = filepath.Base(yamlPath)
	}
	relYAML = filepath.ToSlash(relYAML)

	raw, err := os.ReadFile(yamlPath)
	if err != nil {
		return []string{fmt.Sprintf("contract formalization.yaml unreadable (%s): %v", relYAML, err)}
	}

	var violations []string
	topSec := ""
	subSec := ""
	subSecIndent := -1
	blockScalarIndent := -1

	type mainResultItem struct {
		declaration string
		file        string
	}
	var curMainResult *mainResultItem
	var mainResults []mainResultItem
	mainResultItemIndent := -1
	flushMainResult := func() {
		if curMainResult != nil {
			mainResults = append(mainResults, *curMainResult)
			curMainResult = nil
		}
	}

	leanCleanCache := map[string]string{}
	sourceArxivIDs := map[string]struct{}{}
	nonSourceArxivIDs := map[string]struct{}{}

	recordArxivIDs := func(line, section string) {
		codeLine := line
		if idx := strings.Index(codeLine, " #"); idx >= 0 {
			codeLine = codeLine[:idx]
		}
		for _, m := range palomarArxivIDRegexp().FindAllStringSubmatch(codeLine, -1) {
			if len(m) < 2 || m[1] == "" {
				continue
			}
			if section == "sources" {
				sourceArxivIDs[m[1]] = struct{}{}
			} else {
				nonSourceArxivIDs[m[1]] = struct{}{}
			}
		}
	}

	lines := strings.Split(strings.ReplaceAll(string(raw), "\r\n", "\n"), "\n")
	for _, rawLn := range lines {
		trimmedRight := strings.TrimRight(rawLn, " \t")
		trimmed := strings.TrimSpace(trimmedRight)
		if trimmed == "" || strings.HasPrefix(trimmed, "#") {
			continue
		}
		indent := len(trimmedRight) - len(strings.TrimLeft(trimmedRight, " "))
		if blockScalarIndent >= 0 {
			if indent > blockScalarIndent {
				recordArxivIDs(trimmedRight, topSec)
				continue
			}
			blockScalarIndent = -1
		}

		if indent == 0 && !strings.HasPrefix(trimmed, "-") {
			flushMainResult()
			mainResultItemIndent = -1
			if k, v, ok := splitYAMLKeyVal(trimmed); ok {
				topSec = k
				subSec = ""
				subSecIndent = -1
				recordArxivIDs(trimmedRight, topSec)
				if isYAMLBlockScalarOpener(v) {
					blockScalarIndent = indent
				}
			}
			continue
		}

		recordArxivIDs(trimmedRight, topSec)

		if !strings.HasPrefix(trimmed, "-") && (subSecIndent < 0 || indent <= subSecIndent) {
			if k, v, ok := splitYAMLKeyVal(trimmed); ok && (v == "" || isYAMLBlockScalarOpener(v)) {
				if topSec == "status" || topSec == "alignment" {
					flushMainResult()
					mainResultItemIndent = -1
					subSec = k
					subSecIndent = indent
					if isYAMLBlockScalarOpener(v) {
						blockScalarIndent = indent
					}
					continue
				}
			}
		}

		isListStart := strings.HasPrefix(trimmed, "- ") || trimmed == "-"
		body := trimmed
		if isListStart {
			body = strings.TrimSpace(strings.TrimPrefix(trimmed, "-"))
		}
		k, v, hasKV := splitYAMLKeyVal(body)
		if !hasKV {
			continue
		}
		if isYAMLBlockScalarOpener(v) {
			blockScalarIndent = indent
			continue
		}
		val := unquotePalomarYAMLScalar(v)

		switch {
		case topSec == "related_formalizations" && k == "relationship":
			if _, ok := validPalomarRelatedRelationships[val]; !ok {
				violations = append(violations, fmt.Sprintf(
					"contract formalization.yaml invalid related_formalizations[].relationship %q in %s",
					val, relYAML,
				))
			}

		case topSec == "status" && subSec == "main_results":
			if isListStart {
				if mainResultItemIndent < 0 {
					mainResultItemIndent = indent
				}
				if indent == mainResultItemIndent {
					flushMainResult()
					curMainResult = &mainResultItem{}
				}
			}
			if curMainResult == nil {
				curMainResult = &mainResultItem{}
			}
			if k == "declaration" {
				curMainResult.declaration = val
			} else if k == "file" && val != "" {
				curMainResult.file = val
				if vErr := checkPalomarYAMLFileExists(repoPath, relYAML, "status.main_results[].file", val); vErr != "" {
					violations = append(violations, vErr)
				}
			}

		case topSec == "alignment" && subSec == "statements":
			if k == "file" && val != "" {
				if vErr := checkPalomarYAMLFileExists(repoPath, relYAML, "alignment.statements[].file", val); vErr != "" {
					violations = append(violations, vErr)
				}
			}
		}
	}
	flushMainResult()

	for _, mr := range mainResults {
		if mr.declaration == "" || mr.file == "" || !strings.HasSuffix(strings.ToLower(mr.file), ".lean") {
			continue
		}
		if !reSingleLeanIdent.MatchString(mr.declaration) {
			continue
		}
		cleanRel := filepath.ToSlash(filepath.Clean(filepath.FromSlash(mr.file)))
		if cleanRel == "" || strings.HasPrefix(cleanRel, "../") || cleanRel == ".." || filepath.IsAbs(mr.file) {
			continue
		}
		fullPath := filepath.Join(repoPath, filepath.FromSlash(cleanRel))
		cleanSrc, ok := leanCleanCache[fullPath]
		if !ok {
			data, rErr := os.ReadFile(fullPath)
			if rErr != nil {
				continue
			}
			cleanSrc = StripLeanSource(string(data))
			leanCleanCache[fullPath] = cleanSrc
		}
		if !leanFileDeclaresSymbol(cleanSrc, mr.declaration) {
			violations = append(violations, fmt.Sprintf(
				"contract formalization.yaml status.main_results[] declaration %q not declared in %s (%s)",
				mr.declaration, mr.file, relYAML,
			))
		}
	}

	if len(sourceArxivIDs) > 0 {
		var undeclared []string
		for id := range nonSourceArxivIDs {
			if id == palomarSpecArxivID {
				continue
			}
			if _, ok := sourceArxivIDs[id]; !ok {
				undeclared = append(undeclared, id)
			}
		}
		slices.Sort(undeclared)
		for _, id := range undeclared {
			violations = append(violations, fmt.Sprintf(
				"contract formalization.yaml cites undeclared arXiv:%s outside sources[] in %s",
				id, relYAML,
			))
		}
	}

	return violations
}

func checkPalomarYAMLFileExists(repoPath, relYAML, fieldLabel, relFile string) string {
	cleanRel := filepath.ToSlash(filepath.Clean(filepath.FromSlash(strings.TrimSpace(relFile))))
	if cleanRel == "" || cleanRel == "." || strings.HasPrefix(cleanRel, "../") || cleanRel == ".." || filepath.IsAbs(relFile) {
		return fmt.Sprintf("contract formalization.yaml invalid %s path in %s: %q", fieldLabel, relYAML, relFile)
	}
	fullPath := filepath.Join(repoPath, filepath.FromSlash(cleanRel))
	st, err := os.Stat(fullPath)
	if err != nil || st.IsDir() {
		return fmt.Sprintf("contract formalization.yaml %s not found on disk in %s: %s", fieldLabel, relYAML, relFile)
	}
	return ""
}

func splitYAMLKeyVal(s string) (string, string, bool) {
	idx := strings.IndexByte(s, ':')
	if idx <= 0 {
		return "", "", false
	}
	if idx+1 < len(s) && s[idx+1] != ' ' && s[idx+1] != '\t' {
		return "", "", false
	}
	k := strings.TrimSpace(s[:idx])
	if k == "" || strings.ContainsAny(k, " \t\"'") {
		return "", "", false
	}
	v := strings.TrimSpace(s[idx+1:])
	return k, v, true
}

func isYAMLBlockScalarOpener(v string) bool {
	switch strings.TrimSpace(v) {
	case ">", ">-", ">+", "|", "|-", "|+":
		return true
	default:
		return false
	}
}

func unquotePalomarYAMLScalar(v string) string {
	v = strings.TrimSpace(v)
	if v == "" {
		return ""
	}
	if len(v) >= 2 && v[0] == '"' {
		if end := strings.LastIndexByte(v[1:], '"'); end >= 0 {
			return v[1 : 1+end]
		}
	}
	if len(v) >= 2 && v[0] == '\'' {
		if end := strings.LastIndexByte(v[1:], '\''); end >= 0 {
			return v[1 : 1+end]
		}
	}
	if idx := strings.Index(v, " #"); idx >= 0 {
		v = strings.TrimSpace(v[:idx])
	}
	return v
}

func leanFileDeclaresSymbol(cleanSrc, fqDecl string) bool {
	leaf := fqDecl
	if dot := strings.LastIndexByte(fqDecl, '.'); dot >= 0 && dot+1 < len(fqDecl) {
		leaf = fqDecl[dot+1:]
	}
	pat := regexp.MustCompile(`(?m)^\s*(?:(?:private|protected|noncomputable|unsafe|partial|scoped|local)\s+)*(?:theorem|lemma|def|abbrev|structure|inductive|class|axiom|instance)\s+(?:[A-Za-z0-9_'.]+\.)?` + regexp.QuoteMeta(leaf) + `\b`)
	if pat.MatchString(cleanSrc) {
		return true
	}
	if strings.Contains(cleanSrc, "to_additive") && strings.Contains(cleanSrc, leaf) {
		return true
	}
	return false
}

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
)

// SpecConeSchemaVersion identifies the Kernel #8B SpecConeAudit v2 JSON schema.
const SpecConeSchemaVersion = "palomar.kernel8b.speccone.v2"

// SpecAuditOptions configures `palomar-verify spec-audit`.
type SpecAuditOptions struct {
	RepoLabel       string
	ChallengePath   string
	ComparatorPath  string
	LakefilePath    string
	RepoRoot        string
	MaxSpecRatioPct int // default 500 (5.00:1)
}

// ConjunctClassification captures per-conjunct separation for headline theorems (PG2-4).
type ConjunctClassification struct {
	Theorem   string `json:"theorem"`
	Line      int    `json:"line"`
	Conjunct  string `json:"conjunct"`
	Category  string `json:"category"` // MATHLIB_NATIVE_UNCONDITIONAL | CUSTOM_DEF_UNCONDITIONAL | ANTECEDENT_GUARDED
	GuardPred string `json:"guard_pred,omitempty"`
}

// AntecedentDischarge records an antecedent guard discharged by an earlier proved theorem (PG2-5).
type AntecedentDischarge struct {
	Predicate      string `json:"predicate"`
	WitnessDef     string `json:"witness_def,omitempty"`
	WitnessTheorem string `json:"witness_theorem"`
	WitnessLine    int    `json:"witness_line"`
}

// SpecConeReport is the deterministic, SHA-256-receipted output of SpecConeAudit v2.
type SpecConeReport struct {
	SchemaVersion                  string                   `json:"schema_version"`
	Version                        string                   `json:"version"`
	RepoLabel                      string                   `json:"repo_label"`
	ChallengeLOC                   int                      `json:"challenge_loc"`
	ImportsMathlib                 bool                     `json:"imports_mathlib"`
	CustomDefsTotal                int                      `json:"custom_defs_total"`
	DefsByKind                     map[string]int           `json:"defs_by_kind"`
	TheoremCount                   int                      `json:"theorem_count"`
	SpecTCBRatio                   float64                  `json:"spec_tcb_ratio"`
	AxiomDecls                     []string                 `json:"axiom_decls"`
	MegatheoremRefs                int                      `json:"megatheorem_refs"`
	ClassicalEpsilonCount          int                      `json:"classical_epsilon_count"`
	TProdCount                     int                      `json:"tprod_count"`
	TSumCount                      int                      `json:"tsum_count"`
	ElabCount                      int                      `json:"elab_count"`
	ModifyEnvCount                 int                      `json:"modify_env_count"`
	TypeOfIndirections             int                      `json:"type_of_indirections"`
	NoncomputableCount             int                      `json:"noncomputable_count"`
	ClassicalCount                 int                      `json:"classical_count"`
	K7Signals                      map[string]int           `json:"k7_signals"`
	DischargedAntecedents          []AntecedentDischarge    `json:"discharged_antecedents"`
	UnwitnessedAntecedentPreds     []string                 `json:"unwitnessed_antecedent_predicates"`
	UnwitnessedAntecedentTheorems  []string                 `json:"unwitnessed_antecedent_theorems"`
	UnconditionalMathlibConjuncts  []ConjunctClassification `json:"unconditional_mathlib_conjuncts"`
	ComparatorTargetCount          int                      `json:"comparator_target_count"`
	ComparatorInternalProofTargets int                      `json:"comparator_internal_proof_targets"`
	DisabledKernels                []string                 `json:"disabled_kernels"`
	LakefileUncoveredRoots         []string                 `json:"lakefile_uncovered_roots"`
	TrustRank                      int                      `json:"trust_rank"`
	TrustRankLabel                 string                   `json:"trust_rank_label"`
	AdmittedToPureCore             bool                     `json:"admitted_to_pure_core"`
	TrustGrade                     string                   `json:"trust_grade"`
	Flags                          []string                 `json:"flags"`
	ReceiptSHA256                  string                   `json:"receipt_sha256"`
}

var (
	reSpecDef        = regexp.MustCompile(`^\s*(?:@\[.*?\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(def|structure|class|inductive|abbrev|opaque|instance)\s+([^\s:({]+)`)
	reSpecAxiom      = regexp.MustCompile(`^\s*(?:@\[.*?\]\s*)*(?:private\s+|protected\s+)?axiom\s+([^\s:({]+)`)
	reSpecThm        = regexp.MustCompile(`^\s*(?:@\[.*?\]\s*)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(theorem|lemma|example)\b(?:\s+([^\s:({]+))?`)
	reSpecImport     = regexp.MustCompile(`^\s*import\s+([^\s]+)`)
	reSpecElab       = regexp.MustCompile(`(?m)^\s*(?:local\s+|scoped\s+)?elab\b`)
	reSpecModifyEnv  = regexp.MustCompile(`\bmodifyEnv\b`)
	reSpecEpsilon    = regexp.MustCompile(`\bClassical\.epsilon\b`)
	reSpecTypeOf     = regexp.MustCompile(`type_of%`)
	reSpecNoncomp    = regexp.MustCompile(`\bnoncomputable\b`)
	reSpecClassical  = regexp.MustCompile(`\bClassical\b`)
	reSpecMega       = regexp.MustCompile(`(?i)\bmegatheorem\b|PaperLib\.\w*Axiom`)
	reSpecAntGuard   = regexp.MustCompile(`(?:∀|forall)\s+[^:\n→]*,\s*([A-Z][A-Za-z0-9_.]*)\b[^→\n]*(?:→|->)`)
	reSpecExistsPred = regexp.MustCompile(`(?:∃|\b(?:Exists|Nonempty|Inhabited)\b)[^:\n]*?\b([A-Z][A-Za-z0-9_.]*)\b`)
	reSpecK7Map      = map[string]*regexp.Regexp{
		"unsafe":         regexp.MustCompile(`\bunsafe\b`),
		"partial":        regexp.MustCompile(`\bpartial\b`),
		"implemented_by": regexp.MustCompile(`\bimplemented_by\b`),
		"extern":         regexp.MustCompile(`@\[extern\b`),
		"initialize":     regexp.MustCompile(`(?m)^\s*(?:builtin_)?initialize\b`),
		"native_decide":  regexp.MustCompile(`\bnative_decide\b`),
	}
	reSpecTomlDefaultTargets = regexp.MustCompile(`(?s)defaultTargets\s*=\s*\[(.*?)\]`)
	reSpecTomlName           = regexp.MustCompile(`(?m)^\s*name\s*=\s*"([^"]+)"`)
	reSpecTomlRoots          = regexp.MustCompile(`(?s)roots\s*=\s*\[(.*?)\]`)
	reSpecQuotedStr          = regexp.MustCompile(`"([^"]+)"`)
)

var specTrivialCarrierNames = map[string]struct{}{
	"Nat": {}, "Int": {}, "Real": {}, "Rat": {}, "Fin": {}, "Finset": {},
	"List": {}, "Set": {}, "Type": {}, "Prop": {}, "Field": {}, "Ring": {},
	"Group": {}, "Module": {}, "NumberField": {}, "Fintype": {}, "Countable": {},
	"MeasurableSpace": {}, "Matrix": {}, "Polynomial": {}, "Vector": {},
	"Complex": {}, "RatFunc": {}, "Bool": {}, "String": {}, "Char": {},
}

func splitTopLevelConjuncts(stmt string) []string {
	var parts []string
	depthParen := 0
	depthBrack := 0
	depthBrace := 0
	start := 0
	runes := []rune(stmt)
	for i := 0; i < len(runes); i++ {
		switch runes[i] {
		case '(':
			depthParen++
		case ')':
			if depthParen > 0 {
				depthParen--
			}
		case '[':
			depthBrack++
		case ']':
			if depthBrack > 0 {
				depthBrack--
			}
		case '{':
			depthBrace++
		case '}':
			if depthBrace > 0 {
				depthBrace--
			}
		case '∧':
			if depthParen == 0 && depthBrack == 0 && depthBrace == 0 {
				seg := strings.TrimSpace(string(runes[start:i]))
				if seg != "" {
					parts = append(parts, seg)
				}
				start = i + 1
			}
		}
	}
	if tail := strings.TrimSpace(string(runes[start:])); tail != "" {
		parts = append(parts, tail)
	}
	return parts
}

func extractLakefileUncoveredRoots(lakefileText, challengeClean string, compTargets []string) []string {
	if strings.TrimSpace(lakefileText) == "" {
		return []string{}
	}
	defaultSet := make(map[string]struct{})
	if m := reSpecTomlDefaultTargets.FindStringSubmatch(lakefileText); len(m) == 2 {
		for _, q := range reSpecQuotedStr.FindAllStringSubmatch(m[1], -1) {
			defaultSet[q[1]] = struct{}{}
		}
	}

	var candidateRoots []string
	parts := strings.Split(lakefileText, "[[lean_lib]]")
	for _, rawBlk := range parts[1:] {
		body := rawBlk
		if nextSec := strings.Index(body, "[["); nextSec >= 0 {
			body = body[:nextSec]
		}
		libName := ""
		if nm := reSpecTomlName.FindStringSubmatch(body); len(nm) == 2 {
			libName = nm[1]
		}
		var roots []string
		if rm := reSpecTomlRoots.FindStringSubmatch(body); len(rm) == 2 {
			for _, q := range reSpecQuotedStr.FindAllStringSubmatch(rm[1], -1) {
				roots = append(roots, q[1])
			}
		} else if libName != "" {
			roots = append(roots, libName)
		}
		// Only flag roots whose owning library is excluded from defaultTargets (when defaultTargets is specified)
		// OR roots with zero presence in Challenge.lean and comparator.json.
		inDefault := len(defaultSet) == 0
		if _, ok := defaultSet[libName]; ok {
			inDefault = true
		}
		for _, r := range roots {
			if r == "Challenge" || r == "Results" || strings.HasPrefix(r, "Top") {
				continue
			}
			inChallenge := strings.Contains(challengeClean, r)
			inComp := false
			for _, t := range compTargets {
				if strings.HasPrefix(t, r+".") || t == r {
					inComp = true
					break
				}
			}
			if !inChallenge && !inComp && !inDefault {
				candidateRoots = append(candidateRoots, r)
			}
		}
	}
	candidateRoots = DedupStrings(candidateRoots)
	slices.Sort(candidateRoots)
	if candidateRoots == nil {
		return []string{}
	}
	return candidateRoots
}

// AuditSpecConeText analyzes a Lean 4 Challenge/specification text along with
// optional comparator.json and lakefile.toml texts under SpecConeAudit v2
// (PG2-4, PG2-5, PG2-6).
func AuditSpecConeText(
	repoLabel string,
	leanSource string,
	comparatorRaw []byte,
	lakefileText string,
	maxSpecRatioPct int,
) SpecConeReport {
	if maxSpecRatioPct <= 0 {
		maxSpecRatioPct = 500
	}
	clean := StripLeanSource(leanSource)
	lines := strings.Split(clean, "\n")
	rawTrim := strings.TrimSuffix(strings.ReplaceAll(leanSource, "\r\n", "\n"), "\n")
	rawLineCount := 0
	if rawTrim != "" {
		rawLineCount = strings.Count(rawTrim, "\n") + 1
	}

	importsMathlib := false
	defsByKind := map[string]int{
		"def":       0,
		"structure": 0,
		"class":     0,
		"inductive": 0,
		"abbrev":    0,
		"opaque":    0,
		"instance":  0,
	}
	definedSymbols := make(map[string]struct{}, 256)
	topLevelDefined := make(map[string]struct{}, 64)
	defExistsPreds := make(map[string][]string) // defName -> predicates existentially asserted in body

	type thmRec struct {
		line  int
		rank  int
		name  string
		ns    string
		stmt  string
		block string
	}
	type scopeFrame struct {
		isNS bool
		name string
	}
	var axiomDecls []string
	var theorems []thmRec
	scopeStack := []scopeFrame{}
	currentNS := func() string {
		var parts []string
		for _, f := range scopeStack {
			if f.isNS && f.name != "" {
				parts = append(parts, f.name)
			}
		}
		return strings.Join(parts, ".")
	}

	for idx, ln := range lines {
		trimLn := strings.TrimSpace(ln)
		if trimLn == "new_file" || strings.HasPrefix(trimLn, "new_file ") {
			scopeStack = scopeStack[:0]
			continue
		}
		if m := reLeanNamespaceDecl.FindStringSubmatch(ln); len(m) == 2 {
			scopeStack = append(scopeStack, scopeFrame{isNS: true, name: m[1]})
		} else if m := reLeanSectionDecl.FindStringSubmatch(ln); len(m) >= 1 {
			secName := ""
			if len(m) >= 2 {
				secName = m[1]
			}
			scopeStack = append(scopeStack, scopeFrame{isNS: false, name: secName})
		} else if m := reLeanEndDecl.FindStringSubmatch(ln); len(m) >= 1 {
			endName := ""
			if len(m) >= 2 {
				endName = m[1]
			}
			if endName == "" {
				if len(scopeStack) > 0 {
					scopeStack = scopeStack[:len(scopeStack)-1]
				}
			} else {
				for k := len(scopeStack) - 1; k >= 0; k-- {
					if scopeStack[k].name == endName {
						scopeStack = scopeStack[:k]
						break
					}
				}
			}
		}

		if m := reSpecImport.FindStringSubmatch(ln); len(m) == 2 {
			imp := m[1]
			if imp == "Mathlib" || strings.HasPrefix(imp, "Mathlib.") {
				importsMathlib = true
			}
		}
		if m := reSpecAxiom.FindStringSubmatch(ln); len(m) == 2 {
			axiomDecls = append(axiomDecls, m[1])
			continue
		}
		if m := reSpecDef.FindStringSubmatch(ln); len(m) == 3 {
			kind := m[1]
			sym := m[2]
			defsByKind[kind]++
			definedSymbols[sym] = struct{}{}
			curNS := currentNS()
			fullSym := sym
			if curNS != "" {
				fullSym = curNS + "." + sym
				definedSymbols[fullSym] = struct{}{}
			} else {
				topLevelDefined[sym] = struct{}{}
			}
			// Capture up to 4 lines of definition body (stopping at next decl/end) to detect existential witnesses like LLC
			endIdx := min(len(lines), idx+4)
			defBodyLines := []string{ln}
			for j := idx + 1; j < endIdx; j++ {
				tj := strings.TrimSpace(lines[j])
				if reSpecDef.MatchString(lines[j]) || reSpecThm.MatchString(lines[j]) || strings.HasPrefix(tj, "end ") || tj == "end" {
					break
				}
				defBodyLines = append(defBodyLines, lines[j])
			}
			body := strings.Join(defBodyLines, " ")
			for _, em := range reSpecExistsPred.FindAllStringSubmatch(body, -1) {
				pred := em[1]
				short := pred
				if dot := strings.LastIndexByte(pred, '.'); dot >= 0 {
					short = pred[dot+1:]
				}
				if _, triv := specTrivialCarrierNames[short]; !triv {
					defExistsPreds[fullSym] = append(defExistsPreds[fullSym], pred)
					defExistsPreds[sym] = append(defExistsPreds[sym], pred)
				}
			}
			continue
		}
		if m := reSpecThm.FindStringSubmatch(ln); len(m) >= 2 {
			name := ""
			if len(m) >= 3 && m[2] != "" {
				name = m[2]
			} else {
				name = fmt.Sprintf("example_L%d", idx+1)
			}
			endIdx := min(len(lines), idx+12)
			blockLines := []string{ln}
			for j := idx + 1; j < endIdx; j++ {
				if reSpecThm.MatchString(lines[j]) || reSpecDef.MatchString(lines[j]) || strings.HasPrefix(strings.TrimSpace(lines[j]), "end ") {
					break
				}
				blockLines = append(blockLines, lines[j])
				if strings.Contains(lines[j], ":= sorry") || strings.Contains(lines[j], ":= by") {
					break
				}
			}
			block := strings.Join(blockLines, " ")
			stmt := block
			if ci := strings.Index(stmt, ":"); ci >= 0 {
				stmt = stmt[ci+1:]
			}
			if ai := strings.Index(stmt, ":="); ai >= 0 {
				stmt = stmt[:ai]
			}
			theorems = append(theorems, thmRec{
				line:  idx + 1,
				rank:  len(theorems),
				name:  name,
				ns:    currentNS(),
				stmt:  strings.TrimSpace(stmt),
				block: block,
			})
		}
	}

	customDefsTotal := 0
	for k, v := range defsByKind {
		if k != "instance" {
			customDefsTotal += v
		}
	}
	thmCount := len(theorems)
	denom := max(1, thmCount)
	specRatio := float64(customDefsTotal) / float64(denom)

	// Index existential discharge providers strictly by topological (theorem_rank, conjunct_idx) (PG2-5).
	type witnessInfo struct {
		defName string
		thmName string
		line    int
		rank    int
		conjIdx int
	}
	witnessByPred := make(map[string]witnessInfo)
	betterWitness := func(cand, cur witnessInfo) bool {
		if cand.rank != cur.rank {
			return cand.rank < cur.rank
		}
		if cand.conjIdx != cur.conjIdx {
			return cand.conjIdx < cur.conjIdx
		}
		// Prefer more specific (longer, qualified) witness_def deterministically, then lexicographical.
		if len(cand.defName) != len(cur.defName) {
			return len(cand.defName) > len(cur.defName)
		}
		if cand.defName != cur.defName {
			return cand.defName < cur.defName
		}
		return cand.thmName < cur.thmName
	}
	recordWitness := func(pred, defName, thmName string, line, rank, conjIdx int) {
		short := pred
		if dot := strings.LastIndexByte(pred, '.'); dot >= 0 {
			short = pred[dot+1:]
		}
		cand := witnessInfo{defName: defName, thmName: thmName, line: line, rank: rank, conjIdx: conjIdx}
		for _, key := range []string{pred, short} {
			cur, exists := witnessByPred[key]
			if !exists || betterWitness(cand, cur) {
				witnessByPred[key] = cand
			}
		}
	}

	sortedDefSyms := make([]string, 0, len(defExistsPreds))
	for k := range defExistsPreds {
		sortedDefSyms = append(sortedDefSyms, k)
	}
	slices.SortFunc(sortedDefSyms, func(a, b string) int {
		if len(a) != len(b) {
			if len(a) > len(b) {
				return -1
			}
			return 1
		}
		return strings.Compare(a, b)
	})

	for _, t := range theorems {
		fullThm := t.name
		if t.ns != "" {
			fullThm = t.ns + "." + t.name
		}
		conjs := splitTopLevelConjuncts(t.stmt)
		for cIdx, conj := range conjs {
			if strings.Contains(conj, "→") || strings.Contains(conj, "->") {
				continue
			}
			for _, em := range reSpecExistsPred.FindAllStringSubmatch(conj, -1) {
				pred := em[1]
				short := pred
				if dot := strings.LastIndexByte(pred, '.'); dot >= 0 {
					short = pred[dot+1:]
				}
				if _, triv := specTrivialCarrierNames[short]; !triv {
					recordWitness(pred, "", fullThm, t.line, t.rank, cIdx)
				}
			}
			for _, defSym := range sortedDefSyms {
				if strings.Contains(conj, defSym) {
					for _, p := range defExistsPreds[defSym] {
						recordWitness(p, defSym, fullThm, t.line, t.rank, cIdx)
					}
				}
			}
		}
	}

	dischargedSeen := make(map[string]AntecedentDischarge)
	unwitnessedPredsSet := make(map[string]struct{})
	var unwitnessedThms []string
	var unconditionalMathlib []ConjunctClassification

	for _, t := range theorems {
		fullThm := t.name
		if t.ns != "" {
			fullThm = t.ns + "." + t.name
		}
		conjs := splitTopLevelConjuncts(t.stmt)
		thmUnwitnessed := false
		for cIdx, conj := range conjs {
			cTrim := strings.TrimSpace(conj)
			// Per-conjunct Mathlib-native separation (PG2-4): only root-level defs can shadow _root_.*
			if strings.HasPrefix(cTrim, "_root_.") && !strings.Contains(cTrim, "→") && !strings.Contains(cTrim, "->") {
				bare := strings.TrimPrefix(cTrim, "_root_.")
				if _, shadowed := topLevelDefined[bare]; !shadowed {
					unconditionalMathlib = append(unconditionalMathlib, ConjunctClassification{
						Theorem:  fullThm,
						Line:     t.line,
						Conjunct: cTrim,
						Category: "MATHLIB_NATIVE_UNCONDITIONAL",
					})
				}
			}

			// Antecedent guard checking with acyclic (rank, conjIdx) cross-theorem discharge (PG2-5)
			for _, gm := range reSpecAntGuard.FindAllStringSubmatch(conj, -1) {
				pred := gm[1]
				short := pred
				if dot := strings.LastIndexByte(pred, '.'); dot >= 0 {
					short = pred[dot+1:]
				}
				if _, triv := specTrivialCarrierNames[short]; triv {
					continue
				}
				w, ok := witnessByPred[pred]
				if !ok {
					w, ok = witnessByPred[short]
				}
				if ok && (w.rank < t.rank || (w.rank == t.rank && w.conjIdx < cIdx)) {
					dischargedSeen[pred] = AntecedentDischarge{
						Predicate:      pred,
						WitnessDef:     w.defName,
						WitnessTheorem: w.thmName,
						WitnessLine:    w.line,
					}
					continue
				}
				unwitnessedPredsSet[pred] = struct{}{}
				thmUnwitnessed = true
			}
		}
		if thmUnwitnessed {
			unwitnessedThms = append(unwitnessedThms, fullThm)
		}
	}

	var dischargedList []AntecedentDischarge
	for _, d := range dischargedSeen {
		dischargedList = append(dischargedList, d)
	}
	slices.SortFunc(dischargedList, func(a, b AntecedentDischarge) int {
		return strings.Compare(a.Predicate, b.Predicate)
	})
	if dischargedList == nil {
		dischargedList = []AntecedentDischarge{}
	}

	unwitnessedPreds := make([]string, 0, len(unwitnessedPredsSet))
	for p := range unwitnessedPredsSet {
		unwitnessedPreds = append(unwitnessedPreds, p)
	}
	slices.Sort(unwitnessedPreds)
	unwitnessedThms = DedupStrings(unwitnessedThms)
	slices.Sort(unwitnessedThms)
	if unwitnessedThms == nil {
		unwitnessedThms = []string{}
	}
	if unconditionalMathlib == nil {
		unconditionalMathlib = []ConjunctClassification{}
	}

	epsCount := len(reSpecEpsilon.FindAllStringIndex(clean, -1))
	tprodCount := strings.Count(clean, "∏'")
	tsumCount := strings.Count(clean, "∑'")
	elabCount := len(reSpecElab.FindAllStringIndex(clean, -1))
	modEnvCount := len(reSpecModifyEnv.FindAllStringIndex(clean, -1))
	typeOfCount := len(reSpecTypeOf.FindAllStringIndex(clean, -1))
	noncompCount := len(reSpecNoncomp.FindAllStringIndex(clean, -1))
	classicalCount := len(reSpecClassical.FindAllStringIndex(clean, -1))
	megaCount := len(reSpecMega.FindAllStringIndex(leanSource, -1))

	k7Signals := make(map[string]int, len(reSpecK7Map))
	hasK7Forbidden := false
	for k, pat := range reSpecK7Map {
		cnt := len(pat.FindAllStringIndex(clean, -1))
		k7Signals[k] = cnt
		if cnt > 0 {
			hasK7Forbidden = true
		}
	}

	// Parse optional comparator.json
	compTargets := 0
	compInternalProofs := 0
	var compTargetNames []string
	var disabledKernels []string
	var permittedAxioms []string
	if len(comparatorRaw) > 0 {
		var rawMap map[string]any
		if json.Unmarshal(comparatorRaw, &rawMap) == nil {
			if tn, ok := rawMap["theorem_names"].([]any); ok {
				compTargets = len(tn)
				for _, item := range tn {
					if s, ok := item.(string); ok {
						compTargetNames = append(compTargetNames, s)
						if strings.Contains(s, "._proof_") {
							compInternalProofs++
						}
					}
				}
			}
			if pa, ok := rawMap["permitted_axioms"].([]any); ok {
				for _, item := range pa {
					if s, ok := item.(string); ok {
						permittedAxioms = append(permittedAxioms, s)
					}
				}
			}
			for _, pair := range [][2]string{
				{"enable_nanoda", "nanoda"},
				{"enable_con_ron", "con-ron"},
				{"enable_con_leche", "con-leche"},
				{"enable_leanchecker", "leanchecker"},
				{"enable_lean4lean", "lean4lean"},
			} {
				if val, exists := rawMap[pair[0]]; exists {
					if b, ok := val.(bool); ok && !b {
						disabledKernels = append(disabledKernels, pair[1])
					}
				}
			}
		}
	}
	slices.Sort(disabledKernels)
	if disabledKernels == nil {
		disabledKernels = []string{}
	}

	uncoveredRoots := extractLakefileUncoveredRoots(lakefileText, clean, compTargetNames)

	hasNonStdAxiom := false
	hasChoiceOrQuot := false
	for _, a := range permittedAxioms {
		switch a {
		case "propext":
		case "Classical.choice", "Quot.sound":
			hasChoiceOrQuot = true
		default:
			hasNonStdAxiom = true
		}
	}

	trustRank := 0
	trustLabel := "CONSTRUCTIVE_PURE"
	if hasK7Forbidden || hasNonStdAxiom {
		trustRank = 3
		trustLabel = "FORBIDDEN_AXIOM"
	} else if len(axiomDecls) > 0 || megaCount > 0 {
		trustRank = 2
		trustLabel = "MEGATHEOREM_UNPROVED"
	} else if importsMathlib || classicalCount > 0 || noncompCount > 0 || hasChoiceOrQuot {
		trustRank = 1
		trustLabel = "CLASSICAL_STANDARD"
	}

	// PG2-6 Fail-Closed Pure-Core Admission Gate
	specSealed := trustRank == 0 &&
		!importsMathlib &&
		len(disabledKernels) == 0 &&
		len(unwitnessedThms) == 0 &&
		epsCount == 0 &&
		tprodCount == 0 &&
		tsumCount == 0 &&
		elabCount == 0 &&
		modEnvCount == 0 &&
		len(uncoveredRoots) == 0 &&
		(customDefsTotal*100 <= maxSpecRatioPct*denom)

	var flags []string
	if thmCount > 0 && customDefsTotal*100 > maxSpecRatioPct*thmCount {
		flags = append(flags, "SPEC_TCB_EXPANSION_OVER_BUDGET")
	}
	if len(unwitnessedThms) > 0 {
		flags = append(flags, "UNWITNESSED_ANTECEDENT_OBLIGATIONS")
	}
	if len(dischargedList) > 0 {
		flags = append(flags, "ANTECEDENTS_DISCHARGED_IN_CHALLENGE")
	}
	if len(unconditionalMathlib) > 0 {
		flags = append(flags, "UNCONDITIONAL_MATHLIB_CONJUNCT_PRESENT")
	}
	if epsCount > 0 {
		flags = append(flags, "CLASSICAL_EPSILON_TOTALIZATION_PRESENT")
	}
	if tprodCount > 0 || tsumCount > 0 {
		flags = append(flags, "TPROD_TSUM_TOTALIZATION_PRESENT")
	}
	if elabCount > 0 || modEnvCount > 0 {
		flags = append(flags, "CHALLENGE_ELAB_MODIFY_ENV_PRESENT")
	}
	if len(uncoveredRoots) > 0 {
		flags = append(flags, "LAKEFILE_UNCOVERED_ROOTS_PRESENT")
	}
	if typeOfCount > 0 {
		flags = append(flags, "TYPE_OF_ALIAS_INDIRECTION")
	}
	if trustRank == 2 {
		flags = append(flags, "MEGATHEOREM_TAINT_PRESENT")
	}
	if trustRank == 3 {
		flags = append(flags, "K7_OR_FORBIDDEN_AXIOM_DETECTED")
	}
	if len(disabledKernels) > 0 {
		flags = append(flags, "PARANOID_KERNEL_DISABLED_IN_MANIFEST")
	}
	if compInternalProofs > 0 {
		flags = append(flags, "COMPARATOR_INTERNAL_PROOF_DILUTION")
	}
	if !specSealed {
		flags = append(flags, "BM6_QUARANTINED_FROM_PURE_CORE")
	}
	slices.Sort(flags)
	if flags == nil {
		flags = []string{}
	}

	trustGrade := "CLASSICAL_COMPACT_SPEC"
	switch {
	case trustRank == 3:
		trustGrade = "REJECT_FORBIDDEN_TRUST_BOUNDARY"
	case trustRank == 2:
		trustGrade = "TAINTED_MEGATHEOREM_UNPROVED"
	case len(disabledKernels) > 0:
		trustGrade = "DERIVATION_PARTIAL_SPEC_UNAUDITED"
	case len(unwitnessedThms) > 0 || epsCount > 0 || tprodCount > 0 || tsumCount > 0 || elabCount > 0 || modEnvCount > 0 || len(uncoveredRoots) > 0 || (thmCount > 0 && customDefsTotal*100 > maxSpecRatioPct*thmCount):
		trustGrade = "SPEC_AUDIT_REQUIRED"
	case specSealed:
		trustGrade = "PURE_INIT_SPEC_SEALED"
	}

	slices.Sort(axiomDecls)
	if axiomDecls == nil {
		axiomDecls = []string{}
	}

	rep := SpecConeReport{
		SchemaVersion:                  SpecConeSchemaVersion,
		Version:                        Version,
		RepoLabel:                      repoLabel,
		ChallengeLOC:                   rawLineCount,
		ImportsMathlib:                 importsMathlib,
		CustomDefsTotal:                customDefsTotal,
		DefsByKind:                     defsByKind,
		TheoremCount:                   thmCount,
		SpecTCBRatio:                   float64(int(specRatio*10000+0.5)) / 10000.0,
		AxiomDecls:                     axiomDecls,
		MegatheoremRefs:                megaCount,
		ClassicalEpsilonCount:          epsCount,
		TProdCount:                     tprodCount,
		TSumCount:                      tsumCount,
		ElabCount:                      elabCount,
		ModifyEnvCount:                 modEnvCount,
		TypeOfIndirections:             typeOfCount,
		NoncomputableCount:             noncompCount,
		ClassicalCount:                 classicalCount,
		K7Signals:                      k7Signals,
		DischargedAntecedents:          dischargedList,
		UnwitnessedAntecedentPreds:     unwitnessedPreds,
		UnwitnessedAntecedentTheorems:  unwitnessedThms,
		UnconditionalMathlibConjuncts:  unconditionalMathlib,
		ComparatorTargetCount:          compTargets,
		ComparatorInternalProofTargets: compInternalProofs,
		DisabledKernels:                disabledKernels,
		LakefileUncoveredRoots:         uncoveredRoots,
		TrustRank:                      trustRank,
		TrustRankLabel:                 trustLabel,
		AdmittedToPureCore:             specSealed,
		TrustGrade:                     trustGrade,
		Flags:                          flags,
	}

	canonBytes, _ := json.Marshal(rep)
	sum := sha256.Sum256(canonBytes)
	rep.ReceiptSHA256 = hex.EncodeToString(sum[:])
	return rep
}

// AuditSpecCone loads Challenge.lean and optional comparator.json / lakefile.toml
// from disk and runs SpecConeAudit v2.
func AuditSpecCone(opts SpecAuditOptions) (SpecConeReport, error) {
	if strings.TrimSpace(opts.ChallengePath) == "" {
		return SpecConeReport{}, fmt.Errorf("spec-audit requires --challenge <Challenge.lean>")
	}
	chBytes, err := os.ReadFile(opts.ChallengePath)
	if err != nil {
		return SpecConeReport{}, fmt.Errorf("read challenge %s: %w", opts.ChallengePath, err)
	}
	var compRaw []byte
	if strings.TrimSpace(opts.ComparatorPath) != "" {
		compRaw, err = os.ReadFile(opts.ComparatorPath)
		if err != nil {
			return SpecConeReport{}, fmt.Errorf("read comparator %s: %w", opts.ComparatorPath, err)
		}
	}
	lakeText := ""
	if strings.TrimSpace(opts.LakefilePath) != "" {
		lb, lErr := os.ReadFile(opts.LakefilePath)
		if lErr != nil {
			return SpecConeReport{}, fmt.Errorf("read lakefile %s: %w", opts.LakefilePath, lErr)
		}
		lakeText = string(lb)
	} else if strings.TrimSpace(opts.RepoRoot) != "" {
		for _, cand := range []string{"lakefile.toml", "lean/lakefile.toml"} {
			if lb, lErr := os.ReadFile(filepath.Join(opts.RepoRoot, filepath.FromSlash(cand))); lErr == nil {
				lakeText = string(lb)
				break
			}
		}
	}
	label := strings.TrimSpace(opts.RepoLabel)
	if label == "" {
		label = filepath.Base(filepath.Dir(opts.ChallengePath))
	}
	return AuditSpecConeText(label, string(chBytes), compRaw, lakeText, opts.MaxSpecRatioPct), nil
}

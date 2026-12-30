package palomar

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"sync"
	"time"
)

const (
	k67PassiveStart = "__PALOMAR_K67_PASSIVE_START__"
	k67PassiveEnd   = "__PALOMAR_K67_PASSIVE_END__"
	k67ExecStart    = "__PALOMAR_K67_EXEC_START__"
	k67ExecEnd      = "__PALOMAR_K67_EXEC_END__"
)

var (
	getReK7InitDecl = sync.OnceValue(func() *regexp.Regexp {
		return regexp.MustCompile(`(?m)^\s*(?:(?:private|protected|local|scoped)\s+)*(?:builtin_)?initialize\b`)
	})
	getReK7InitAttr = sync.OnceValue(func() *regexp.Regexp {
		return regexp.MustCompile(`@\[[^\]]*\b(?:builtin_)?init\b`)
	})

	k7CliDriverLeaves = map[string]bool{
		"EmitGoldenVectors": true,
		"Main":              true,
		"ExporterMain":      true,
		"MathlibExporter":   true,
		"NativeAU":          true,
		"CLI":               true,
		"Driver":            true,
		"DumpGolden":        true,
		"BenchMain":         true,
	}

	k7TrustCriticalSegments = map[string]bool{
		"Spec":         true,
		"SecuritySpec": true,
		"HoistedSpec":  true,
		"Proofs":       true,
		"Challenge":    true,
		"BugInjection": true,
	}

	k7AllowedStandardAxioms = map[string]bool{
		"propext":          true,
		"Classical.choice": true,
		"Quot.sound":       true,
	}
)

// DecideQedLeafEq1 implements arXiv:2612.17783 Eq. (1) three-valued release policy
// (passed | failed | inconclusive). Advisor signals are structurally absent from
// its signature (Advisor Non-Interference).
func DecideQedLeafEq1(
	phase1Passed bool,
	phase2Scanned bool,
	trustCriticalCount int,
	forbiddenAxiomCount int,
	missingTargetsCount int,
) string {
	if !phase1Passed || trustCriticalCount > 0 || forbiddenAxiomCount > 0 {
		return "failed"
	}
	if !phase2Scanned || missingTargetsCount > 0 {
		return "inconclusive"
	}
	return "passed"
}

func isVendorRelPath(relSlash string, includeCore bool) bool {
	parts := strings.Split(relSlash, "/")
	for _, p := range parts {
		if strings.EqualFold(p, "Vendor") || strings.EqualFold(p, "third_party") || strings.EqualFold(p, "neg") {
			return true
		}
	}
	if !includeCore {
		base := filepath.Base(relSlash)
		if strings.HasPrefix(base, "ConstellationCoreSingle") {
			return true
		}
	}
	return false
}

func isVendorModName(modName string, includeCore bool) bool {
	if modName == "Vendor" || strings.HasPrefix(modName, "Vendor.") || strings.Contains(modName, ".Vendor.") {
		return true
	}
	if !includeCore {
		if modName == "ConstellationCore" ||
			strings.HasPrefix(modName, "ConstellationCore.") ||
			strings.HasPrefix(modName, "ConstellationCoreSingle") {
			return true
		}
	}
	return false
}

func isCliDriverOnlyModule(modName string) bool {
	segs := strings.Split(modName, ".")
	if len(segs) == 0 {
		return false
	}
	for _, s := range segs {
		if k7TrustCriticalSegments[s] {
			return false
		}
	}
	leaf := segs[len(segs)-1]
	return k7CliDriverLeaves[leaf] || strings.HasPrefix(leaf, "Emit")
}

func extractJSONBetweenMarkers(out, startMarker, endMarker string) (string, bool) {
	si := strings.Index(out, startMarker)
	if si < 0 {
		return "", false
	}
	rest := out[si+len(startMarker):]
	ei := strings.Index(rest, endMarker)
	if ei < 0 {
		return "", false
	}
	return strings.TrimSpace(rest[:ei]), true
}

func leanQuoteString(s string) string {
	b, _ := json.Marshal(s)
	return string(b)
}

type oleanEntry struct {
	Module string
	Path   string
}

func discoverBuiltOleans(lakeDir string, includeCore bool) []oleanEntry {
	libRoot := filepath.Join(lakeDir, ".lake", "build", "lib", "lean")
	if st, err := os.Stat(libRoot); err != nil || !st.IsDir() {
		libRoot = filepath.Join(lakeDir, ".lake", "build", "lib")
	}
	if st, err := os.Stat(libRoot); err != nil || !st.IsDir() {
		return nil
	}
	var out []oleanEntry
	_ = filepath.WalkDir(libRoot, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			if strings.EqualFold(d.Name(), "Vendor") || strings.EqualFold(d.Name(), "third_party") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.EqualFold(filepath.Ext(d.Name()), ".olean") {
			return nil
		}
		rel, rErr := filepath.Rel(libRoot, p)
		if rErr != nil {
			return nil
		}
		relSlash := filepath.ToSlash(rel)
		mod := strings.TrimSuffix(relSlash, ".olean")
		mod = strings.ReplaceAll(mod, "/", ".")
		if mod == "" || isVendorModName(mod, includeCore) {
			return nil
		}
		out = append(out, oleanEntry{Module: mod, Path: p})
		return nil
	})
	slices.SortFunc(out, func(a, b oleanEntry) int {
		return strings.Compare(a.Module, b.Module)
	})
	return out
}

func runLeanHelperScript(
	ctx context.Context,
	timeout time.Duration,
	lakeDir string,
	scriptPath string,
) (string, string, error) {
	tcSpec := ""
	if rawTC, err := os.ReadFile(filepath.Join(lakeDir, "lean-toolchain")); err == nil {
		tcSpec = strings.TrimSpace(string(rawTC))
	}
	if prefix, err := ResolveLeanToolchainPrefix(tcSpec); err == nil {
		leanExe := filepath.Join(prefix, "bin", leanExeName("lean"))
		if _, stErr := os.Stat(leanExe); stErr == nil {
			leanPath := buildLakeLeanPath(lakeDir, prefix)
			return runBoundedCmd(ctx, timeout, lakeDir, []string{"LEAN_PATH=" + leanPath}, leanExe, scriptPath)
		}
	}
	return runBoundedCmd(ctx, timeout, lakeDir, nil, "lake", "env", "lean", scriptPath)
}

// runPassiveOleanInitGate runs a zero-candidate-import `Lean.readModuleData`
// verifier on raw-flagged `.olean` binaries without importing or executing any
// candidate module.
func runPassiveOleanInitGate(
	ctx context.Context,
	lakeDir string,
	flagged []oleanEntry,
) ([]string, error) {
	if len(flagged) == 0 {
		return nil, nil
	}
	pairs := make([]string, 0, len(flagged))
	for _, f := range flagged {
		pairs = append(pairs, fmt.Sprintf("(%s, %s)", leanQuoteString(f.Module), leanQuoteString(filepath.ToSlash(f.Path))))
	}
	script := fmt.Sprintf(`import Lean
open Lean

namespace PalomarK67PassiveInitGate

def jsonEscape (s : String) : String :=
  let rec go (cs : List Char) (acc : String) : String :=
    match cs with
    | [] => acc
    | '"' :: rest => go rest (acc ++ "\\\"")
    | '\\' :: rest => go rest (acc ++ "\\\\")
    | '\n' :: rest => go rest (acc ++ "\\n")
    | '\r' :: rest => go rest (acc ++ "\\r")
    | '\t' :: rest => go rest (acc ++ "\\t")
    | c :: rest => go rest (acc.push c)
  "\"" ++ go s.toList "" ++ "\""

def main : IO Unit := do
  let files : List (String × String) := [%s]
  let mut rows : List String := []
  for (modName, olPath) in files do
    let (md, _region) ← Lean.readModuleData olPath
    for (extName, entries) in md.entries do
      let s := toString extName
      if (s == "Lean.regularInitAttr" || s == "Lean.builtinInitAttr" || s == "Lean.initAttr") && !entries.isEmpty then
        rows := rows ++ [jsonEscape (modName ++ ":" ++ s ++ "(" ++ toString entries.size ++ ")")]
  IO.println %s
  IO.println ("{\"hits\":[" ++ String.intercalate "," rows ++ "]}")
  IO.println %s

end PalomarK67PassiveInitGate

#eval PalomarK67PassiveInitGate.main
`, strings.Join(pairs, ", "), leanQuoteString(k67PassiveStart), leanQuoteString(k67PassiveEnd))

	tmpDir, err := os.MkdirTemp("", "palomar-k67-passive-*")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmpDir)
	sp := filepath.Join(tmpDir, "PassiveInitGate.lean")
	if err := os.WriteFile(sp, []byte(script), 0o644); err != nil {
		return nil, err
	}

	stdout, stderr, err := runLeanHelperScript(ctx, 90*time.Second, lakeDir, sp)
	out := stdout + "\n" + stderr
	if err != nil {
		return nil, fmt.Errorf("passive readModuleData gate failed (err=%v): %s", err, clipSnippet(out, 240))
	}
	payloadStr, ok := extractJSONBetweenMarkers(out, k67PassiveStart, k67PassiveEnd)
	if !ok {
		return nil, fmt.Errorf("passive readModuleData gate missing JSON markers: %s", clipSnippet(out, 200))
	}
	var parsed struct {
		Hits []string `json:"hits"`
	}
	if uErr := json.Unmarshal([]byte(payloadStr), &parsed); uErr != nil {
		return nil, fmt.Errorf("passive readModuleData gate invalid JSON: %v", uErr)
	}
	return parsed.Hits, nil
}

// scanPhase1PreImportInitializers executes QED_LEAF Phase 1 strictly before any
// candidate `.olean` is imported.
func scanPhase1PreImportInitializers(
	ctx context.Context,
	repoPath string,
	lakeDir string,
	oleans []oleanEntry,
	includeCore bool,
) (hits []string, err error) {
	// 1a. Source-level scan across non-vendor, non-neg .lean files.
	_ = filepath.WalkDir(lakeDir, func(p string, d os.DirEntry, wErr error) error {
		if wErr != nil {
			return nil
		}
		if d.IsDir() {
			if shouldSkipAuditDir(d.Name()) || strings.EqualFold(d.Name(), "Vendor") || strings.EqualFold(d.Name(), "neg") {
				return filepath.SkipDir
			}
			return nil
		}
		if !strings.EqualFold(filepath.Ext(d.Name()), ".lean") || IsNegativeLeanFile(d.Name()) {
			return nil
		}
		rel, rErr := filepath.Rel(repoPath, p)
		if rErr != nil {
			rel = filepath.Base(p)
		}
		relSlash := filepath.ToSlash(rel)
		if isVendorRelPath(relSlash, includeCore) {
			return nil
		}
		raw, rErr := os.ReadFile(p)
		if rErr != nil {
			return nil
		}
		cleaned := StripLeanCommentsAndStrings(string(raw))
		if getReK7InitDecl().MatchString(cleaned) || getReK7InitAttr().MatchString(cleaned) {
			hits = append(hits, fmt.Sprintf("PRE_IMPORT_INITIALIZER_BLOCKED:src:%s", relSlash))
		}
		return nil
	})

	// 1b. Raw binary scan of `.olean` files followed by zero-import passive
	// `Lean.readModuleData` confirmation.
	var rawFlagged []oleanEntry
	for _, ol := range oleans {
		raw, rErr := os.ReadFile(ol.Path)
		if rErr != nil {
			continue
		}
		if bytes.Contains(raw, []byte("regularInitAttr")) ||
			bytes.Contains(raw, []byte("builtinInitAttr")) ||
			bytes.Contains(raw, []byte("initAttr")) {
			rawFlagged = append(rawFlagged, ol)
		}
	}
	if len(rawFlagged) > 0 {
		passiveHits, pErr := runPassiveOleanInitGate(ctx, lakeDir, rawFlagged)
		if pErr != nil {
			return hits, pErr
		}
		for _, h := range passiveHits {
			hits = append(hits, fmt.Sprintf("PRE_IMPORT_INITIALIZER_BLOCKED:olean:%s", h))
		}
	}
	slices.Sort(hits)
	return DedupStrings(hits), nil
}

// collectKernel67TargetTheorems discovers headline target theorems from
// comparator.json and Challenge.lean / Axioms.lean.
func collectKernel67TargetTheorems(repoPath, lakeDir string) []string {
	var out []string
	compPaths := []string{
		filepath.Join(repoPath, "comparator.json"),
		filepath.Join(lakeDir, "comparator.json"),
	}
	if entries, err := os.ReadDir(filepath.Join(repoPath, "comparator")); err == nil {
		for _, e := range entries {
			if !e.IsDir() && strings.EqualFold(filepath.Ext(e.Name()), ".json") {
				compPaths = append(compPaths, filepath.Join(repoPath, "comparator", e.Name()))
			}
		}
	}
	for _, cp := range compPaths {
		raw, err := os.ReadFile(cp)
		if err != nil {
			continue
		}
		var doc map[string]any
		if json.Unmarshal(raw, &doc) != nil {
			continue
		}
		for _, key := range []string{"theorem_names", "theorems", "targets", "flagships", "challenge_theorems"} {
			arr, ok := doc[key].([]any)
			if !ok {
				continue
			}
			for _, item := range arr {
				switch v := item.(type) {
				case string:
					if s := strings.TrimSpace(v); s != "" {
						out = append(out, s)
					}
				case map[string]any:
					for _, nk := range []string{"lean_name", "theorem", "name", "symbol"} {
						if ns, ok := v[nk].(string); ok && strings.TrimSpace(ns) != "" {
							out = append(out, strings.TrimSpace(ns))
							break
						}
					}
				}
			}
		}
		if len(out) > 0 {
			break
		}
	}

	if len(out) == 0 {
		for _, chPath := range []string{
			filepath.Join(lakeDir, "Challenge.lean"),
			filepath.Join(repoPath, "Challenge.lean"),
			filepath.Join(lakeDir, "CertAxioms.lean"),
			filepath.Join(lakeDir, "Axioms.lean"),
		} {
			raw, err := os.ReadFile(chPath)
			if err != nil {
				continue
			}
			cleanComments := StripLeanCommentsOnly(string(raw))
			out = append(out, ExtractQualifiedLeanTheorems(cleanComments)...)
			cleanFull := StripLeanSource(string(raw))
			for _, m := range reLeanPrintAxioms.FindAllStringSubmatch(cleanFull, -1) {
				if len(m) == 2 && strings.TrimSpace(m[1]) != "" {
					out = append(out, strings.TrimSpace(m[1]))
				}
			}
			if len(out) > 0 {
				break
			}
		}
	}

	slices.Sort(out)
	return DedupStrings(out)
}

type k67ExecPayload struct {
	Modules         []string `json:"modules"`
	DeclsScanned    int      `json:"decls_scanned"`
	TheoremsScanned int      `json:"theorems_scanned"`
	Findings        []struct {
		Kind        string `json:"kind"`
		Declaration string `json:"declaration"`
		Module      string `json:"module"`
		Detail      string `json:"detail"`
	} `json:"findings"`
	Axioms []struct {
		TheoremName string   `json:"theorem_name"`
		Found       bool     `json:"found"`
		Axioms      []string `json:"axioms"`
	} `json:"axioms"`
	Smuggled []struct {
		Target    string `json:"target"`
		Dep       string `json:"dep"`
		DepModule string `json:"dep_module"`
	} `json:"smuggled"`
	K8Specs    []k8SpecPayload    `json:"k8_specs"`
	K8Theorems []k8TheoremPayload `json:"k8_theorems"`
}

func runPhase2CompiledKernel67(
	ctx context.Context,
	lakeDir string,
	oleans []oleanEntry,
	targetTheorems []string,
	includeCore bool,
) (*k67ExecPayload, error) {
	oleanPairs := make([]string, 0, len(oleans))
	for _, ol := range oleans {
		oleanPairs = append(oleanPairs, fmt.Sprintf("(%s, %s)", leanQuoteString(ol.Module), leanQuoteString(filepath.ToSlash(ol.Path))))
	}
	thmLits := make([]string, 0, len(targetTheorems))
	for _, t := range targetTheorems {
		thmLits = append(thmLits, leanQuoteString(t))
	}
	incCoreLit := "false"
	if includeCore {
		incCoreLit = "true"
	}

	script := fmt.Sprintf(`import Lean
open Lean

namespace PalomarKernel67Inspector

def initPrefixes : List String := [
  "Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Qq", "Aesop", "ProofWidgets"
]
def includeCore : Bool := %s

def isInitModule (modStr : String) : Bool :=
  modStr == "<builtin>" ||
  initPrefixes.any fun p => modStr == p || modStr.startsWith (p ++ ".")

def isVendorModule (modStr : String) : Bool :=
  modStr == "Vendor" ||
  modStr.startsWith "Vendor." ||
  (modStr.splitOn ".Vendor.").length > 1 ||
  ((!includeCore) && (modStr == "ConstellationCore" ||
    modStr.startsWith "ConstellationCore." ||
    modStr.startsWith "ConstellationCoreSingle"))

def isProofModule (modStr : String) : Bool :=
  (modStr.splitOn ".").any fun s => s == "Proofs"

def isBugInjectionModule (modStr : String) : Bool :=
  (modStr.splitOn ".").any fun s => s == "BugInjection"

def isSmuggledDepForTarget (targetMod : String) (depMod : String) : Bool :=
  if isProofModule depMod then
    true
  else if isBugInjectionModule depMod then
    !isBugInjectionModule targetMod
  else
    false

def moduleNameOf (env : Environment) (n : Name) : String :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.header.moduleNames[idx.toNat]? with
    | some mn => toString mn
    | none => "<unknown>"
  | none => "<builtin>"

def jsonEscape (s : String) : String :=
  let rec go (cs : List Char) (acc : String) : String :=
    match cs with
    | [] => acc
    | '"' :: rest => go rest (acc ++ "\\\"")
    | '\\' :: rest => go rest (acc ++ "\\\\")
    | '\n' :: rest => go rest (acc ++ "\\n")
    | '\r' :: rest => go rest (acc ++ "\\r")
    | '\t' :: rest => go rest (acc ++ "\\t")
    | c :: rest => go rest (acc.push c)
  "\"" ++ go s.toList "" ++ "\""

def jsonList (xs : List String) : String :=
  "[" ++ String.intercalate "," xs ++ "]"

def jsonFinding (kind decl modStr detail : String) : String :=
  "{" ++
    "\"kind\":" ++ jsonEscape kind ++ "," ++
    "\"declaration\":" ++ jsonEscape decl ++ "," ++
    "\"module\":" ++ jsonEscape modStr ++ "," ++
    "\"detail\":" ++ jsonEscape detail ++
  "}"

def isCompilerCtorIdxImpl (env : Environment) (n : Name) (implName : Name) : Bool :=
  match n with
  | .str parent "ctorIdx" =>
    match env.find? parent with
    | some (.inductInfo _) => implName == Name.mkStr n "_impl"
    | _ => false
  | _ => false

def isTruePartial (env : Environment) (n : Name) (cinfo : ConstantInfo) : Bool :=
  match cinfo with
  | .defnInfo di => di.safety == DefinitionSafety.partial
  | .opaqueInfo _ => env.contains (Name.mkStr n "_unsafe_rec")
  | _ => false

def inspectEnvFiltered (env : Environment) (onlyMod? : Option String) : Prod Nat (Prod Nat (List String)) :=
  env.constants.map₁.fold (init := (0, 0, [])) fun (inspected, thms, findings) (n : Name) (cinfo : ConstantInfo) =>
    let modStr := moduleNameOf env n
    let modMatch := match onlyMod? with | some om => modStr == om | none => true
    if (!modMatch) || isInitModule modStr || isVendorModule modStr || n.isInternal then
      (inspected, thms, findings)
    else
      let declStr := toString n
      if declStr.endsWith "._unsafe_rec" || declStr.endsWith ".ctorIdx._impl" then
        (inspected, thms, findings)
      else
        let isThm := match cinfo with | .thmInfo _ => 1 | _ => 0
        let f1 :=
          match Lean.Compiler.getImplementedBy? env n with
          | some implName =>
            if isCompilerCtorIdxImpl env n implName then []
            else [jsonFinding "implemented_by" declStr modStr (toString implName)]
          | none => []
        let f2 :=
          if Lean.isExtern env n then [jsonFinding "extern" declStr modStr "extern_attr"] else []
        let f3 :=
          if ConstantInfo.isUnsafe cinfo then [jsonFinding "unsafe" declStr modStr "constant_is_unsafe"] else []
        let f4 :=
          if isTruePartial env n cinfo then [jsonFinding "partial" declStr modStr "partial_def"] else []
        (inspected + 1, thms + isThm, findings ++ f1 ++ f2 ++ f3 ++ f4)

def inspectEnv (env : Environment) : Prod Nat (Prod Nat (List String)) :=
  inspectEnvFiltered env none

def auditTargetAxioms (env : Environment) (thmStr : String) : CoreM String := do
  let n := thmStr.toName
  match env.find? n with
  | none =>
    return "{\"theorem_name\":" ++ jsonEscape thmStr ++ ",\"found\":false,\"axioms\":[]}"
  | some _ =>
    let axs ← Lean.collectAxioms n
    let axJson := axs.toList.map (fun a => jsonEscape (toString a))
    return "{\"theorem_name\":" ++ jsonEscape thmStr ++ ",\"found\":true,\"axioms\":" ++ jsonList axJson ++ "}"

def collectStatementSmuggling (env : Environment) (thmStr : String) : List String :=
  let n := thmStr.toName
  match env.find? n with
  | none => []
  | some cinfo =>
    let targetMod := moduleNameOf env n
    let rec walk (fuel : Nat) (queue : List Name) (visited : NameSet) (acc : List String) : List String :=
      match fuel, queue with
      | 0, _ => acc
      | _, [] => acc
      | fuel' + 1, cur :: rest =>
        if visited.contains cur then
          walk fuel' rest visited acc
        else
          let visited' := visited.insert cur
          let modStr := moduleNameOf env cur
          if isInitModule modStr || isVendorModule modStr then
            walk fuel' rest visited' acc
          else
            let acc' :=
              if isSmuggledDepForTarget targetMod modStr then
                acc ++ [
                  "{\"target\":" ++ jsonEscape thmStr ++
                  ",\"dep\":" ++ jsonEscape (toString cur) ++
                  ",\"dep_module\":" ++ jsonEscape modStr ++ "}"
                ]
              else acc
            let nextDeps : List Name :=
              match env.find? cur with
              | some (.defnInfo di) =>
                (di.type.getUsedConstants.toList ++ di.value.getUsedConstants.toList)
              | some ci => ci.type.getUsedConstants.toList
              | none => []
            walk fuel' (nextDeps ++ rest) visited' acc'
    walk 4096 cinfo.type.getUsedConstants.toList {} []

%s

def main : IO Unit := do
  let oleanEntries : List (String × String) := [%s]
  let mut libMods : Array Import := #[]
  let mut mainMods : Array (String × Import) := #[]
  for (modName, olPath) in oleanEntries do
    let (md, _region) ← Lean.readModuleData olPath
    let hasMain := md.constNames.any (fun c => c == Name.mkSimple "main")
    let imp : Import := { module := modName.toName }
    if hasMain then
      mainMods := mainMods.push (modName, imp)
    else
      libMods := libMods.push imp

  let targets : List String := [%s]
  let mut mods : List String := []
  let mut totalInspected : Nat := 0
  let mut totalThms : Nat := 0
  let mut allFindings : List String := []
  let mut axMap : List (String × String) := []
  let mut foundTargets : List String := []
  let mut smugRows : List String := []
  let mut k8Specs : List String := []
  let mut k8Theorems : List String := []

  if !libMods.isEmpty then
    let env ← importModules libMods {}
    mods := (env.header.moduleNames.toList.map toString).filter fun m => (!isInitModule m) && (!isVendorModule m)
    let (inspected, thms, findings) := inspectEnv env
    totalInspected := totalInspected + inspected
    totalThms := totalThms + thms
    allFindings := allFindings ++ findings
    let ctx : Core.Context := { fileName := "<palomar-k67>", fileMap := default }
    let st : Core.State := { env := env }
    for t in targets do
      if (env.find? t.toName).isSome then
        let (row, _) ← (auditTargetAxioms env t).toIO ctx st
        axMap := axMap ++ [(t, row)]
        foundTargets := foundTargets ++ [t]
        smugRows := smugRows ++ collectStatementSmuggling env t
    k8Specs := k8Specs ++ k8ExtractSpecs env
    k8Theorems := k8Theorems ++ k8ExtractTheorems env targets

  -- Audit each executable module exporting main in its own isolated importModules
  -- pass so repositories with multiple entrypoints (e.g. EmitGoldenVectors + EmitPnviVectors)
  -- never collide on Lean environment duplicate main errors.
  for (modName, mImp) in mainMods do
    let mEnv ← importModules #[mImp] {}
    if !mods.contains modName then
      mods := mods ++ [modName]
    let onlyFilter : Option String := if libMods.isEmpty then none else some modName
    let (inspected, thms, findings) := inspectEnvFiltered mEnv onlyFilter
    totalInspected := totalInspected + inspected
    totalThms := totalThms + thms
    allFindings := allFindings ++ findings
    let ctx : Core.Context := { fileName := "<palomar-k67-main>", fileMap := default }
    let st : Core.State := { env := mEnv }
    let mut newlyFound : List String := []
    for t in targets do
      if (!foundTargets.contains t) && (mEnv.find? t.toName).isSome then
        let (row, _) ← (auditTargetAxioms mEnv t).toIO ctx st
        axMap := axMap ++ [(t, row)]
        foundTargets := foundTargets ++ [t]
        newlyFound := newlyFound ++ [t]
        smugRows := smugRows ++ collectStatementSmuggling mEnv t
    if libMods.isEmpty then
      k8Specs := k8Specs ++ k8ExtractSpecs mEnv
      k8Theorems := k8Theorems ++ k8ExtractTheorems mEnv targets
    else if !newlyFound.isEmpty then
      k8Theorems := k8Theorems ++ k8ExtractTheorems mEnv newlyFound

  let mut axRows : List String := []
  for t in targets do
    match axMap.find? (fun p => p.1 == t) with
    | some (_, row) => axRows := axRows ++ [row]
    | none =>
      axRows := axRows ++ ["{\"theorem_name\":" ++ jsonEscape t ++ ",\"found\":false,\"axioms\":[]}"]

  IO.println %s
  IO.println (
    "{" ++
      "\"modules\":" ++ jsonList (mods.map jsonEscape) ++ "," ++
      "\"decls_scanned\":" ++ toString totalInspected ++ "," ++
      "\"theorems_scanned\":" ++ toString totalThms ++ "," ++
      "\"findings\":" ++ jsonList allFindings ++ "," ++
      "\"axioms\":" ++ jsonList axRows ++ "," ++
      "\"smuggled\":" ++ jsonList smugRows ++ "," ++
      "\"k8_specs\":" ++ jsonList k8Specs ++ "," ++
      "\"k8_theorems\":" ++ jsonList k8Theorems ++
    "}"
  )
  IO.println %s

end PalomarKernel67Inspector

#eval PalomarKernel67Inspector.main
`, incCoreLit, k8LeanExtractorSnippet, strings.Join(oleanPairs, ", "), strings.Join(thmLits, ", "), leanQuoteString(k67ExecStart), leanQuoteString(k67ExecEnd))

	tmpDir, err := os.MkdirTemp("", "palomar-k67-exec-*")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmpDir)
	sp := filepath.Join(tmpDir, "Kernel67Inspector.lean")
	if err := os.WriteFile(sp, []byte(script), 0o644); err != nil {
		return nil, err
	}

	stdout, stderr, err := runLeanHelperScript(ctx, 120*time.Second, lakeDir, sp)
	out := stdout + "\n" + stderr
	if err != nil {
		return nil, fmt.Errorf("compiled Kernel #6/#7 inspector failed (err=%v): %s", err, clipSnippet(out, 300))
	}
	payloadStr, ok := extractJSONBetweenMarkers(out, k67ExecStart, k67ExecEnd)
	if !ok {
		return nil, fmt.Errorf("compiled Kernel #6/#7 inspector missing JSON markers: %s", clipSnippet(out, 240))
	}
	var payload k67ExecPayload
	if uErr := json.Unmarshal([]byte(payloadStr), &payload); uErr != nil {
		return nil, fmt.Errorf("compiled Kernel #6/#7 inspector invalid JSON: %v", uErr)
	}
	return &payload, nil
}

func isConstellationCoreRepo(repoPath string, lakeDirs []string) bool {
	base := strings.ToLower(strings.TrimSpace(filepath.Base(repoPath)))
	if base == "constellation-core" || strings.HasPrefix(base, "constellation-core-") || strings.HasPrefix(base, "constellation-core_") {
		return true
	}
	for _, ld := range lakeDirs {
		for _, lf := range []string{"lakefile.toml", "lakefile.lean"} {
			raw, err := os.ReadFile(filepath.Join(ld, lf))
			if err != nil {
				continue
			}
			s := string(raw)
			if strings.Contains(s, `name = "ConstellationCore"`) ||
				strings.Contains(s, `name = "constellation-core"`) ||
				strings.Contains(s, "lean_lib ConstellationCore") {
				return true
			}
		}
	}
	return false
}

func runKernel67(ctx context.Context, repoPath string, lakeDirs []string, rep *AuditReport) ([]k8SpecPayload, []k8TheoremPayload) {
	if rep.LeanPosFiles == 0 {
		return nil, nil
	}

	k6 := &Kernel6Report{
		Status:     "INCONCLUSIVE",
		ZeroWrites: true,
	}
	k7 := &Kernel7Report{
		SchemaVersion:          Kernel7SchemaVersion,
		Outcome:                "inconclusive",
		AdvisorNonInterference: true,
		Phase1PreImportPassed:  true,
	}

	if len(lakeDirs) == 0 {
		rep.Kernel6TrustedClosure = k6
		rep.Kernel7QedLeaf = k7
		rep.Violations = append(rep.Violations, "kernel67: no Lake project (lakefile.toml/lakefile.lean) found for compiled .olean audit")
		return nil, nil
	}

	includeCore := isConstellationCoreRepo(repoPath, lakeDirs)
	totalMissingTargets := 0
	totalForbiddenAxioms := 0
	anyPhase2Scanned := false
	var allK8Specs []k8SpecPayload
	var allK8Theorems []k8TheoremPayload

	for _, ld := range lakeDirs {
		oleans := discoverBuiltOleans(ld, includeCore)
		// Phase 1: Pre-import raw initializer gate (NEVER imports candidate modules).
		initHits, p1Err := scanPhase1PreImportInitializers(ctx, repoPath, ld, oleans, includeCore)
		if p1Err != nil {
			k7.Phase1PreImportPassed = false
			k7.PreImportInitializerHits = append(k7.PreImportInitializerHits, fmt.Sprintf("PRE_IMPORT_GATE_ERROR:%v", p1Err))
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel7 pre-import gate error: %v", p1Err))
			continue
		}
		if len(initHits) > 0 {
			k7.Phase1PreImportPassed = false
			k7.PreImportInitializerHits = append(k7.PreImportInitializerHits, initHits...)
			for _, h := range initHits {
				k7.TrustCriticalViolations = append(k7.TrustCriticalViolations, Kernel7Violation{
					Kind:        "initialize",
					Declaration: h,
					Module:      filepath.Base(ld),
					Detail:      "PRE_IMPORT_INITIALIZER_BLOCKED",
					Severity:    "TRUST_CRITICAL",
				})
				rep.Violations = append(rep.Violations, fmt.Sprintf("kernel7 qed_leaf: %s", h))
			}
			// Strictly abort BEFORE Phase 2 when Phase 1 blocks an initializer.
			continue
		}

		if len(oleans) == 0 {
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel67: no built .olean files under %s (run lake build first)", ld))
			continue
		}

		targets := collectKernel67TargetTheorems(repoPath, ld)
		payload, p2Err := runPhase2CompiledKernel67(ctx, ld, oleans, targets, includeCore)
		if p2Err != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel67 phase2 inspector error: %v", p2Err))
			continue
		}
		anyPhase2Scanned = true
		k7.ModulesScanned += len(payload.Modules)
		k7.DeclsScanned += payload.DeclsScanned
		k7.TheoremsScanned += payload.TheoremsScanned
		allK8Specs = append(allK8Specs, payload.K8Specs...)
		allK8Theorems = append(allK8Theorems, payload.K8Theorems...)

		for _, f := range payload.Findings {
			if f.Kind == "partial" && isCliDriverOnlyModule(f.Module) {
				k7.CliDriverPartials = append(k7.CliDriverPartials, fmt.Sprintf("%s:%s", f.Module, f.Declaration))
				continue
			}
			k7.TrustCriticalViolations = append(k7.TrustCriticalViolations, Kernel7Violation{
				Kind:        f.Kind,
				Declaration: f.Declaration,
				Module:      f.Module,
				Detail:      f.Detail,
				Severity:    "TRUST_CRITICAL",
			})
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel7 qed_leaf TRUST_CRITICAL %s in %s (%s: %s)", f.Kind, f.Module, f.Declaration, f.Detail))
		}

		for _, ax := range payload.Axioms {
			k6.CheckedTargets++
			if !ax.Found {
				totalMissingTargets++
				rep.Violations = append(rep.Violations, fmt.Sprintf("kernel67 target theorem not found in compiled .olean: %s", ax.TheoremName))
				continue
			}
			if len(ax.Axioms) == 0 {
				k7.ZeroAxiomTargets++
			}
			for _, a := range ax.Axioms {
				k7.AxiomsObserved = append(k7.AxiomsObserved, a)
				if !k7AllowedStandardAxioms[a] {
					totalForbiddenAxioms++
					k7.TrustCriticalViolations = append(k7.TrustCriticalViolations, Kernel7Violation{
						Kind:        "forbidden_axiom",
						Declaration: ax.TheoremName,
						Module:      filepath.Base(ld),
						Detail:      a,
						Severity:    "TRUST_CRITICAL",
					})
					rep.Violations = append(rep.Violations, fmt.Sprintf("kernel7 qed_leaf forbidden axiom %q on %s", a, ax.TheoremName))
				}
			}
		}

		for _, sm := range payload.Smuggled {
			k6.SmuggledFindings = append(k6.SmuggledFindings, Kernel6Finding{
				Target:    sm.Target,
				Dep:       sm.Dep,
				DepModule: sm.DepModule,
			})
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel6 #trusted_closure FAIL_STATEMENT_SMUGGLING: %s depends on %s (%s)", sm.Target, sm.Dep, sm.DepModule))
		}
	}

	k7.Phase2CompiledScanned = anyPhase2Scanned
	k7.PreImportInitializerHits = DedupStrings(k7.PreImportInitializerHits)
	k7.CliDriverPartials = DedupStrings(k7.CliDriverPartials)
	k7.AxiomsObserved = DedupStrings(k7.AxiomsObserved)
	slices.Sort(k7.AxiomsObserved)
	k7.Outcome = DecideQedLeafEq1(
		k7.Phase1PreImportPassed,
		k7.Phase2CompiledScanned,
		len(k7.TrustCriticalViolations),
		totalForbiddenAxioms,
		totalMissingTargets,
	)

	k6.SmuggledCount = len(k6.SmuggledFindings)
	if !k7.Phase1PreImportPassed || k6.SmuggledCount > 0 {
		k6.Status = "FAIL_STATEMENT_SMUGGLING"
	} else if k7.Phase2CompiledScanned && totalMissingTargets == 0 {
		k6.Status = "PASS_TRUSTED_CLOSURE"
	} else {
		k6.Status = "INCONCLUSIVE"
	}

	rep.Kernel6TrustedClosure = k6
	rep.Kernel7QedLeaf = k7
	if k6.Status == "PASS_TRUSTED_CLOSURE" {
		rep.KernelsPassed = DedupStrings(append(rep.KernelsPassed, "kernel6-trusted-closure"))
	}
	if k7.Outcome == "passed" {
		rep.KernelsPassed = DedupStrings(append(rep.KernelsPassed, "kernel7-qed-leaf"))
	}
	slices.Sort(rep.KernelsPassed)
	return allK8Specs, allK8Theorems
}

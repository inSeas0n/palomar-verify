package palomar

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"time"
)

var (
	reHostPathLeak = regexp.MustCompile(`(?i)[a-z]:(?:\\{1,4}|/)(?:users|antigravity)[^\s"',)]*`)
	reUnixHomeLeak = regexp.MustCompile(`(?:/home/[A-Za-z0-9._-]+|/Users/[A-Za-z0-9._-]+)`)
)

// ComputeLeanTrustProfile classifies a verified Lean repository into
// arXiv:2612.19369 CheckingClass (C0..C3) and ArtifactBoundary (M | T | A).
func ComputeLeanTrustProfile(repoPath string, rep *AuditReport) *LeanTrustProfile {
	if rep.LeanPosFiles == 0 {
		return nil
	}
	checking := "C3"
	if !rep.LeanLexicalClean {
		checking = "C0"
	}
	if rep.Kernel7QedLeaf != nil {
		if rep.Kernel7QedLeaf.Outcome == "failed" {
			checking = "C0"
		} else if rep.Kernel7QedLeaf.Outcome == "inconclusive" && checking == "C3" {
			checking = "C1"
		}
	}
	if rep.Kernel6TrustedClosure != nil && rep.Kernel6TrustedClosure.Status == "FAIL_STATEMENT_SMUGGLING" {
		checking = "C0"
	}
	if rep.Kernel8Refuto != nil {
		if rep.Kernel8Refuto.Status == "FAIL_REFUTO_VACUOUS" {
			checking = "C0"
		} else if rep.Kernel8Refuto.Status == "INCONCLUSIVE" && checking == "C3" {
			checking = "C1"
		}
	}
	for _, v := range rep.Violations {
		if strings.HasPrefix(v, "paranoid kernel ") && strings.Contains(v, " rejected ") {
			checking = "C0"
			break
		}
		if strings.HasPrefix(v, "paranoid forbidden axiom") || strings.HasPrefix(v, "paranoid lean compile failed") || strings.HasPrefix(v, "paranoid lean compile detected sorry") {
			checking = "C0"
			break
		}
	}
	if checking == "C3" {
		if rep.Mode == ModeLeanK167 || rep.Kernels == Kernels6To8 || rep.Kernels == Kernels1To5 {
			checking = "C2"
		} else if !rep.Palomar8KernelPassed {
			if hasLeanK1(rep.KernelsPassed) && rep.Kernel6TrustedClosure != nil && rep.Kernel6TrustedClosure.Status == "PASS_TRUSTED_CLOSURE" &&
				rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Outcome == "passed" &&
				rep.Kernel8Refuto != nil && rep.Kernel8Refuto.Status == "PASS_REFUTO_CLEAN" {
				checking = "C2"
			} else {
				checking = "C1"
			}
		}
	}

	boundary := "M"
	hasComparator := rep.ComparatorHash != ""
	hasParityArtifact := false
	for _, rel := range []string{
		"artifacts/golden_vectors.json",
		"artifacts/diffo_parity_receipt.json",
		"artifacts/upstream_pin.json",
		"artifacts/paranoid_audit_receipt.json",
	} {
		if _, err := os.Stat(filepath.Join(repoPath, filepath.FromSlash(rel))); err == nil {
			hasParityArtifact = true
			break
		}
	}
	if hasComparator && hasParityArtifact && checking == "C3" {
		boundary = "A"
	} else if hasComparator {
		boundary = "T"
	}
	return &LeanTrustProfile{
		CheckingClass:    checking,
		ArtifactBoundary: boundary,
		Profile:          checking + "/" + boundary,
	}
}

func hasLeanK1(passed []string) bool {
	return slices.Contains(passed, "lean-kernel-challenge") ||
		slices.Contains(passed, "lean-kernel-axioms") ||
		slices.Contains(passed, "lean-kernel-standalone")
}

func hasAllK1To5Kernels(passed []string) bool {
	if !hasLeanK1(passed) {
		return false
	}
	for _, req := range []string{
		"leanchecker-paranoid",
		"nanoda_bin",
		"con-leche",
		"con-ron",
	} {
		if !slices.Contains(passed, req) {
			return false
		}
	}
	return true
}

func hasAllFull7Kernels(passed []string) bool {
	if !hasAllK1To5Kernels(passed) {
		return false
	}
	return slices.Contains(passed, "kernel6-trusted-closure") &&
		slices.Contains(passed, "kernel7-qed-leaf")
}

func hasAllFull8Kernels(passed []string) bool {
	return hasAllFull7Kernels(passed) && slices.Contains(passed, "kernel8-refuto")
}

func sanitizeTextHostPaths(s, absRepo, homeDir string) string {
	if s == "" {
		return s
	}
	out := s
	if absRepo != "" {
		slashRepo := filepath.ToSlash(absRepo)
		out = strings.ReplaceAll(out, absRepo, "<repo>")
		out = strings.ReplaceAll(out, slashRepo, "<repo>")
	}
	if homeDir != "" {
		slashHome := filepath.ToSlash(homeDir)
		out = strings.ReplaceAll(out, homeDir, "<home>")
		out = strings.ReplaceAll(out, slashHome, "<home>")
	}
	out = reHostPathLeak.ReplaceAllString(out, "<host-path>")
	out = reUnixHomeLeak.ReplaceAllString(out, "<home>")
	return out
}

func crossPlatformBase(p string) string {
	s := strings.TrimRight(strings.TrimSpace(p), `/\`)
	if s == "" {
		return ""
	}
	if idx := strings.LastIndexAny(s, `/\`); idx >= 0 {
		return s[idx+1:]
	}
	return s
}

func stripReportHostPaths(rep *AuditReport, absRepo string) {
	homeDir := userHomeDir()
	rep.RepoPath = ""
	rep.DurationMs = 0
	for i := range rep.Violations {
		rep.Violations[i] = sanitizeTextHostPaths(rep.Violations[i], absRepo, homeDir)
	}
	if rep.Contract != nil {
		for i := range rep.Contract.Violations {
			rep.Contract.Violations[i] = sanitizeTextHostPaths(rep.Contract.Violations[i], absRepo, homeDir)
		}
	}
	if rep.Kernel7QedLeaf != nil {
		for i := range rep.Kernel7QedLeaf.PreImportInitializerHits {
			rep.Kernel7QedLeaf.PreImportInitializerHits[i] = sanitizeTextHostPaths(rep.Kernel7QedLeaf.PreImportInitializerHits[i], absRepo, homeDir)
		}
		for i := range rep.Kernel7QedLeaf.TrustCriticalViolations {
			rep.Kernel7QedLeaf.TrustCriticalViolations[i].Declaration = sanitizeTextHostPaths(rep.Kernel7QedLeaf.TrustCriticalViolations[i].Declaration, absRepo, homeDir)
			rep.Kernel7QedLeaf.TrustCriticalViolations[i].Detail = sanitizeTextHostPaths(rep.Kernel7QedLeaf.TrustCriticalViolations[i].Detail, absRepo, homeDir)
		}
	}
	if rep.Kernel8Refuto != nil {
		if rep.Kernel8Refuto.Z3Path != "" {
			rep.Kernel8Refuto.Z3Path = crossPlatformBase(rep.Kernel8Refuto.Z3Path)
		}
		for i := range rep.Kernel8Refuto.Findings {
			rep.Kernel8Refuto.Findings[i].Declaration = sanitizeTextHostPaths(rep.Kernel8Refuto.Findings[i].Declaration, absRepo, homeDir)
			rep.Kernel8Refuto.Findings[i].Detail = sanitizeTextHostPaths(rep.Kernel8Refuto.Findings[i].Detail, absRepo, homeDir)
			rep.Kernel8Refuto.Findings[i].Witness = sanitizeTextHostPaths(rep.Kernel8Refuto.Findings[i].Witness, absRepo, homeDir)
		}
		for i := range rep.Kernel8Refuto.Advisories {
			rep.Kernel8Refuto.Advisories[i].Declaration = sanitizeTextHostPaths(rep.Kernel8Refuto.Advisories[i].Declaration, absRepo, homeDir)
			rep.Kernel8Refuto.Advisories[i].Detail = sanitizeTextHostPaths(rep.Kernel8Refuto.Advisories[i].Detail, absRepo, homeDir)
		}
	}
}

// Audit executes the complete read-only Palomar 8-kernel and contract audit
// against opts.RepoPath and returns a deterministic, fail-closed AuditReport.
func Audit(ctx context.Context, opts AuditOptions) AuditReport {
	start := time.Now()
	mode := strings.ToLower(strings.TrimSpace(opts.Mode))
	if mode == "" {
		mode = ModeFull8
	}
	kernels := strings.ToLower(strings.TrimSpace(opts.Kernels))
	if kernels == "" {
		kernels = KernelsAll
	}
	z3Mode, z3Err := normalizeZ3Mode(opts.Z3Mode)

	absRepo, absErr := filepath.Abs(opts.RepoPath)
	if absErr != nil {
		absRepo = filepath.Clean(opts.RepoPath)
	}

	rep := AuditReport{
		OK:            false,
		Verdict:       "FAIL",
		Version:       Version,
		Mode:          mode,
		Kernels:       kernels,
		Repo:          filepath.Base(absRepo),
		RepoPath:      absRepo,
		KernelsPassed: []string{},
		Violations:    []string{},
	}

	if mode != ModeFull8 && mode != ModeFull7 && mode != ModeLeanK167 {
		rep.Violations = append(rep.Violations, fmt.Sprintf("invalid mode %q (expected %q, %q, or %q)", opts.Mode, ModeFull8, ModeFull7, ModeLeanK167))
		finalizeReport(&rep, absRepo, opts.StripHostPaths, start)
		return rep
	}
	if kernels != KernelsAll && kernels != Kernels1To5 && kernels != Kernels6To8 {
		rep.Violations = append(rep.Violations, fmt.Sprintf("invalid kernels %q (expected %q, %q, or %q)", opts.Kernels, KernelsAll, Kernels1To5, Kernels6To8))
		finalizeReport(&rep, absRepo, opts.StripHostPaths, start)
		return rep
	}
	if z3Err != nil {
		rep.Violations = append(rep.Violations, z3Err.Error())
		finalizeReport(&rep, absRepo, opts.StripHostPaths, start)
		return rep
	}

	st, err := os.Stat(absRepo)
	if err != nil || !st.IsDir() {
		rep.Violations = append(rep.Violations, fmt.Sprintf("target repository directory missing or unreadable: %s", filepath.Base(absRepo)))
		finalizeReport(&rep, absRepo, opts.StripHostPaths, start)
		return rep
	}

	opts.RepoPath = absRepo
	opts.Mode = mode
	opts.Kernels = kernels
	opts.Z3Mode = z3Mode

	runK15 := kernels == KernelsAll || kernels == Kernels1To5
	runK68 := kernels == KernelsAll || kernels == Kernels6To8

	beforeSnap, beforeErr := SnapshotTree(absRepo)

	// 1. Lexical K-hygiene scan (arXiv:2612.19369) + Comparator hash pin.
	ScanLexicalHygiene(absRepo, &rep)
	rep.ComparatorHash = ComputeComparatorHash(absRepo)

	if rep.LeanPosFiles == 0 {
		rep.Violations = append(rep.Violations, "no positive .lean files found in target repository")
	}

	// 2. K6 (#trusted_closure) + K7 (QED_LEAF Phase 1 zero-import gate -> Phase 2 compiled .olean audit)
	//    + K8 (compiled-.olean Expr Refuto + optional Z3 QF_LIA escalation).
	// Run strictly BEFORE K1..K5 so any untrusted initializer in source or .olean is blocked
	// prior to importing candidate modules in any subprocess.
	lakeDirs, _ := discoverLakeAndLeanFiles(absRepo)
	if runK68 {
		k8Specs, k8Theorems := runKernel67(ctx, absRepo, lakeDirs, &rep)
		phase1OK := rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Phase1PreImportPassed
		phase2OK := rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Phase2CompiledScanned
		if rep.LeanPosFiles > 0 {
			evaluateKernel8Refuto(ctx, z3Mode, k8Specs, k8Theorems, phase1OK, phase2OK, &rep)
		}
	} else {
		rep.KernelsSkipped = DedupStrings(append(rep.KernelsSkipped, "k6-k8:skipped_by_kernels_1-5"))
		slices.Sort(rep.KernelsSkipped)
	}

	// 3. K1..K5 replay (Lean 4 Challenge/Axioms + chunked leanexport + 4 NDJSON kernels + lean4lean probe),
	// skipped fail-closed whenever K7 Phase 1 blocked an untrusted initializer.
	if runK15 {
		if rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Phase1PreImportPassed {
			runParanoidKernels(ctx, opts, &rep)
		} else {
			rep.KernelsSkipped = DedupStrings(append(rep.KernelsSkipped, "k1-k5:aborted_by_k7_pre_import_gate"))
			slices.Sort(rep.KernelsSkipped)
		}
	} else {
		rep.KernelsSkipped = DedupStrings(append(rep.KernelsSkipped, "k1-k5:skipped_by_kernels_6-8"))
		slices.Sort(rep.KernelsSkipped)
	}

	// 4. Optional Palomar submission contract validation.
	if opts.CheckContract {
		requireParanoidReceipt := runK15 && mode != ModeLeanK167 && !opts.AllowMissingExternalKernels
		cr := ValidatePalomarContract(absRepo, requireParanoidReceipt, rep.KernelsPassed)
		rep.Contract = cr
		if len(cr.Violations) > 0 {
			rep.Violations = append(rep.Violations, cr.Violations...)
		}
	}

	// 5. Verify zero-writes invariant across the entire target tree.
	afterSnap, afterErr := SnapshotTree(absRepo)
	if beforeErr == nil && afterErr == nil && SnapshotsEqual(beforeSnap, afterSnap) {
		rep.ZeroWrites = true
	} else {
		rep.ZeroWrites = false
		rep.Violations = append(rep.Violations, "audit violated zero-writes invariant on target repository tree")
	}
	if rep.Kernel6TrustedClosure != nil {
		rep.Kernel6TrustedClosure.ZeroWrites = rep.ZeroWrites
	}

	// 6. Compute Palomar 7-kernel & 8-kernel seals, trust profile, and fail-closed verdict.
	rep.Violations = DedupStrings(rep.Violations)
	if rep.Violations == nil {
		rep.Violations = []string{}
	}
	if rep.KernelsPassed == nil {
		rep.KernelsPassed = []string{}
	}

	k6OK := rep.Kernel6TrustedClosure != nil && rep.Kernel6TrustedClosure.Status == "PASS_TRUSTED_CLOSURE"
	k7OK := rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Outcome == "passed"
	k8OK := rep.Kernel8Refuto != nil && rep.Kernel8Refuto.Status == "PASS_REFUTO_CLEAN"

	if runK15 && runK68 && mode != ModeLeanK167 {
		rep.Palomar7KernelPassed = rep.LeanPosFiles > 0 &&
			rep.LeanLexicalClean &&
			rep.ZeroWrites &&
			rep.ParanoidCheckedFiles > 0 &&
			k6OK &&
			k7OK &&
			hasAllFull7Kernels(rep.KernelsPassed)
		rep.Palomar8KernelPassed = rep.Palomar7KernelPassed &&
			k8OK &&
			hasAllFull8Kernels(rep.KernelsPassed)
	} else {
		rep.Palomar7KernelPassed = false
		rep.Palomar8KernelPassed = false
	}

	rep.TrustProfile = ComputeLeanTrustProfile(absRepo, &rep)

	baseOK := len(rep.Violations) == 0 && rep.LeanPosFiles > 0 && rep.LeanLexicalClean && rep.ZeroWrites
	switch {
	case runK15 && runK68:
		if mode == ModeLeanK167 || opts.AllowMissingExternalKernels {
			rep.OK = baseOK && hasLeanK1(rep.KernelsPassed) && k6OK && k7OK && k8OK
		} else {
			rep.OK = baseOK && rep.Palomar8KernelPassed
		}
	case runK15:
		if mode == ModeLeanK167 || opts.AllowMissingExternalKernels {
			rep.OK = baseOK && hasLeanK1(rep.KernelsPassed)
		} else {
			rep.OK = baseOK && rep.ParanoidCheckedFiles > 0 && hasAllK1To5Kernels(rep.KernelsPassed)
		}
	case runK68:
		rep.OK = baseOK && k6OK && k7OK && k8OK
	}

	if rep.OK {
		rep.Verdict = "PASS"
	} else if ((rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Outcome == "inconclusive") ||
		(rep.Kernel8Refuto != nil && rep.Kernel8Refuto.Status == "INCONCLUSIVE")) &&
		rep.LeanLexicalClean &&
		(rep.Kernel6TrustedClosure == nil || rep.Kernel6TrustedClosure.Status != "FAIL_STATEMENT_SMUGGLING") &&
		(rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Outcome != "failed") &&
		(rep.Kernel8Refuto == nil || rep.Kernel8Refuto.Status != "FAIL_REFUTO_VACUOUS") {
		rep.Verdict = "INCONCLUSIVE"
	} else {
		rep.Verdict = "FAIL"
	}

	finalizeReport(&rep, absRepo, opts.StripHostPaths, start)
	return rep
}

func finalizeReport(rep *AuditReport, absRepo string, stripHostPaths bool, start time.Time) {
	if rep.Violations == nil {
		rep.Violations = []string{}
	}
	if rep.KernelsPassed == nil {
		rep.KernelsPassed = []string{}
	}
	rep.DurationMs = time.Since(start).Milliseconds()
	if stripHostPaths {
		stripReportHostPaths(rep, absRepo)
	}
}

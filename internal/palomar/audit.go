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
		if rep.Mode == ModeLeanK167 {
			checking = "C2"
		} else if !rep.Palomar7KernelPassed {
			checking = "C1"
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

func hasAllFull7Kernels(passed []string) bool {
	hasK1 := slices.Contains(passed, "lean-kernel-challenge") ||
		slices.Contains(passed, "lean-kernel-axioms") ||
		slices.Contains(passed, "lean-kernel-standalone")
	if !hasK1 {
		return false
	}
	for _, req := range []string{
		"leanchecker-paranoid",
		"nanoda_bin",
		"con-leche",
		"con-ron",
		"kernel6-trusted-closure",
		"kernel7-qed-leaf",
	} {
		if !slices.Contains(passed, req) {
			return false
		}
	}
	return true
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
}

// Audit executes the complete read-only Palomar 7-kernel and contract audit
// against opts.RepoPath and returns a deterministic, fail-closed AuditReport.
func Audit(ctx context.Context, opts AuditOptions) AuditReport {
	start := time.Now()
	mode := strings.ToLower(strings.TrimSpace(opts.Mode))
	if mode == "" {
		mode = ModeFull7
	}
	absRepo, absErr := filepath.Abs(opts.RepoPath)
	if absErr != nil {
		absRepo = filepath.Clean(opts.RepoPath)
	}

	rep := AuditReport{
		OK:            false,
		Verdict:       "FAIL",
		Version:       Version,
		Mode:          mode,
		Repo:          filepath.Base(absRepo),
		RepoPath:      absRepo,
		KernelsPassed: []string{},
		Violations:    []string{},
	}

	if mode != ModeFull7 && mode != ModeLeanK167 {
		rep.Violations = append(rep.Violations, fmt.Sprintf("invalid mode %q (expected %q or %q)", opts.Mode, ModeFull7, ModeLeanK167))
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

	beforeSnap, beforeErr := SnapshotTree(absRepo)

	// 1. Lexical K-hygiene scan (arXiv:2612.19369) + Comparator hash pin.
	ScanLexicalHygiene(absRepo, &rep)
	rep.ComparatorHash = ComputeComparatorHash(absRepo)

	if rep.LeanPosFiles == 0 {
		rep.Violations = append(rep.Violations, "no positive .lean files found in target repository")
	}

	// 2. K6 (#trusted_closure) + K7 (QED_LEAF Phase 1 zero-import gate -> Phase 2 compiled .olean audit).
	// Run strictly BEFORE K1..K5 so any untrusted initializer in source or .olean is blocked
	// prior to importing candidate modules in any subprocess.
	lakeDirs, _ := discoverLakeAndLeanFiles(absRepo)
	runKernel67(ctx, absRepo, lakeDirs, &rep)

	// 3. K1..K5 replay (Lean 4 Challenge/Axioms + chunked leanexport + 4 NDJSON kernels + lean4lean probe),
	// skipped fail-closed whenever K7 Phase 1 blocked an untrusted initializer.
	if rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Phase1PreImportPassed {
		runParanoidKernels(ctx, opts, &rep)
	} else {
		rep.KernelsSkipped = DedupStrings(append(rep.KernelsSkipped, "k1-k5:aborted_by_k7_pre_import_gate"))
		slices.Sort(rep.KernelsSkipped)
	}

	// 4. Optional Palomar submission contract validation.
	if opts.CheckContract {
		requireParanoidReceipt := mode == ModeFull7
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

	// 6. Compute Palomar 7-kernel seal, trust profile, and fail-closed verdict.
	rep.Violations = DedupStrings(rep.Violations)
	if rep.Violations == nil {
		rep.Violations = []string{}
	}
	if rep.KernelsPassed == nil {
		rep.KernelsPassed = []string{}
	}

	if mode == ModeFull7 {
		rep.Palomar7KernelPassed = rep.LeanPosFiles > 0 &&
			rep.LeanLexicalClean &&
			rep.ZeroWrites &&
			rep.ParanoidCheckedFiles > 0 &&
			rep.Kernel6TrustedClosure != nil &&
			rep.Kernel6TrustedClosure.Status == "PASS_TRUSTED_CLOSURE" &&
			rep.Kernel7QedLeaf != nil &&
			rep.Kernel7QedLeaf.Outcome == "passed" &&
			hasAllFull7Kernels(rep.KernelsPassed)
	} else {
		rep.Palomar7KernelPassed = false
	}

	rep.TrustProfile = ComputeLeanTrustProfile(absRepo, &rep)

	k67OK := rep.Kernel6TrustedClosure != nil &&
		rep.Kernel6TrustedClosure.Status == "PASS_TRUSTED_CLOSURE" &&
		rep.Kernel7QedLeaf != nil &&
		rep.Kernel7QedLeaf.Outcome == "passed"

	if mode == ModeFull7 {
		rep.OK = len(rep.Violations) == 0 && rep.Palomar7KernelPassed
	} else {
		rep.OK = len(rep.Violations) == 0 && rep.LeanPosFiles > 0 && rep.LeanLexicalClean && rep.ZeroWrites && k67OK
	}

	if rep.OK {
		rep.Verdict = "PASS"
	} else if rep.Kernel7QedLeaf != nil &&
		rep.Kernel7QedLeaf.Outcome == "inconclusive" &&
		rep.LeanLexicalClean &&
		(rep.Kernel6TrustedClosure == nil || rep.Kernel6TrustedClosure.Status != "FAIL_STATEMENT_SMUGGLING") {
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

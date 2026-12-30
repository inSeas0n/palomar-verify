package palomar

import (
	"context"
	"crypto/ed25519"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"
)

// SelfTestOptions configures `palomar-verify self-test`.
type SelfTestOptions struct {
	Z3Mode         string
	KernelBinDir   string
	StripHostPaths bool
}

func extractEmbeddedSubtree(srcFS fs.FS, rootSub, dstDir string) error {
	return fs.WalkDir(srcFS, rootSub, func(p string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		rel := strings.TrimPrefix(p, rootSub)
		rel = strings.TrimPrefix(rel, "/")
		if rel == "" {
			return os.MkdirAll(dstDir, 0o755)
		}
		target := filepath.Join(dstDir, filepath.FromSlash(rel))
		if d.IsDir() {
			return os.MkdirAll(target, 0o755)
		}
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			return err
		}
		data, rErr := fs.ReadFile(srcFS, p)
		if rErr != nil {
			return rErr
		}
		return os.WriteFile(target, data, 0o644)
	})
}

func hasAllExternalKernels(explicitBinDir, tcSpec string) bool {
	prefix, err := ResolveLeanToolchainPrefix(tcSpec)
	binDir := ""
	if err == nil {
		binDir = filepath.Join(prefix, "bin")
	}
	for _, tool := range []string{"leanexport", "leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"} {
		if _, ok := ResolveKernelBin(explicitBinDir, binDir, tool); !ok {
			return false
		}
	}
	return true
}

func runLakeBuildDir(ctx context.Context, lakeDir string) error {
	tcSpec := ""
	if raw, err := os.ReadFile(filepath.Join(lakeDir, "lean-toolchain")); err == nil {
		tcSpec = strings.TrimSpace(string(raw))
	}
	prefix, err := ResolveLeanToolchainPrefix(tcSpec)
	if err != nil {
		return fmt.Errorf("resolve Lean toolchain (%s): %w", tcSpec, err)
	}
	lakeExe := filepath.Join(prefix, "bin", leanExeName("lake"))
	if _, stErr := os.Stat(lakeExe); stErr != nil {
		lakeExe = "lake"
	}
	stdout, stderr, runErr := runBoundedCmd(ctx, 120*time.Second, lakeDir, nil, lakeExe, "build")
	if runErr != nil {
		detail := clipSnippet(stderr, 260)
		if detail == "" {
			detail = clipSnippet(stdout, 260)
		}
		return fmt.Errorf("lake build failed: %v (%s)", runErr, detail)
	}
	return nil
}

func summarizeCase(id, category, expected string, rep AuditReport, passed bool, detail string) SelfTestCaseResult {
	res := SelfTestCaseResult{
		ID:                   id,
		Category:             category,
		Passed:               passed,
		Expected:             expected,
		ActualVerdict:        rep.Verdict,
		ZeroWrites:           rep.ZeroWrites,
		Palomar7KernelPassed: rep.Palomar7KernelPassed,
		Palomar8KernelPassed: rep.Palomar8KernelPassed,
		Detail:               detail,
	}
	if rep.Kernel6TrustedClosure != nil {
		res.Kernel6Status = rep.Kernel6TrustedClosure.Status
	}
	if rep.Kernel7QedLeaf != nil {
		res.Kernel7Outcome = rep.Kernel7QedLeaf.Outcome
		p2 := rep.Kernel7QedLeaf.Phase2CompiledScanned
		res.Phase2CompiledScanned = &p2
		res.ZeroAxiomTargets = rep.Kernel7QedLeaf.ZeroAxiomTargets
	}
	if rep.Kernel8Refuto != nil {
		res.Kernel8Status = rep.Kernel8Refuto.Status
		res.Z3Used = rep.Kernel8Refuto.Z3Used
		res.Z3Checks = rep.Kernel8Refuto.Z3Checks
		for _, f := range rep.Kernel8Refuto.Findings {
			res.Kernel8Findings = append(res.Kernel8Findings, f.Kind)
		}
		res.Kernel8Findings = DedupStrings(res.Kernel8Findings)
	}
	return res
}

func hasK7ViolationKind(rep AuditReport, kind string) bool {
	if rep.Kernel7QedLeaf == nil {
		return false
	}
	for _, v := range rep.Kernel7QedLeaf.TrustCriticalViolations {
		if v.Kind == kind && v.Severity == "TRUST_CRITICAL" {
			return true
		}
	}
	return false
}

func hasK8FindingKind(rep AuditReport, kind string) bool {
	if rep.Kernel8Refuto == nil {
		return false
	}
	for _, f := range rep.Kernel8Refuto.Findings {
		if f.Kind == kind {
			return true
		}
	}
	return false
}

// RunSelfTest builds and audits the clean MiniMerkle third-party fixture plus
// all 16/16 live Lean 4.37.0 K6/K7/K8, attestation, and v1.3.0 megascale escape
// fixtures in isolated temporary directories.
func RunSelfTest(ctx context.Context, fixtures fs.FS, opts SelfTestOptions) SelfTestReport {
	start := time.Now()
	z3Mode, z3Err := normalizeZ3Mode(opts.Z3Mode)
	if z3Err != nil {
		return SelfTestReport{
			OK:      false,
			Verdict: "FAIL",
			Version: Version,
			Z3Mode:  opts.Z3Mode,
			Positive: SelfTestCaseResult{
				ID:     "minimerkle_clean",
				Passed: false,
				Detail: z3Err.Error(),
			},
		}
	}

	z3Path, z3Found := DetectZ3Binary(z3Mode)
	repOut := SelfTestReport{
		Version:      Version,
		EscapesTotal: 16,
		Z3Mode:       z3Mode,
		Z3Detected:   z3Found,
		Z3Path:       z3Path,
	}
	if opts.StripHostPaths && repOut.Z3Path != "" {
		repOut.Z3Path = filepath.Base(repOut.Z3Path)
	}

	extAvailable := hasAllExternalKernels(opts.KernelBinDir, "leanprover/lean4:v4.37.0")
	allowMissingExt := !extAvailable

	// 1. Clean MiniMerkle positive fixture.
	repOut.Positive = runSelfTestPositive(ctx, fixtures, z3Mode, opts.KernelBinDir, allowMissingExt, opts.StripHostPaths)
	repOut.PositivePassed = repOut.Positive.Passed

	// 2. All 9/9 live Lean 4.37.0 K6/K7/K8 escape & vacuity fixtures (bounded concurrency).
	type escapeSpec struct {
		id       string
		category string
		expected string
		run      func(context.Context) SelfTestCaseResult
	}
	specs := []escapeSpec{
		{
			id:       "k6_statement_smuggle",
			category: "k6",
			expected: "FAIL_STATEMENT_SMUGGLING (Proofs def in theorem type)",
			run: func(c context.Context) SelfTestCaseResult {
				return runMiniMerkleEscape(c, fixtures, "k6_statement_smuggle", "k6",
					"FAIL_STATEMENT_SMUGGLING", "neg_k6_statement_smuggle.lean",
					"MiniMerkle/Proofs/EscapeProofs.lean",
					"import MiniMerkle\nopen MiniMerkle.Spec\n\ntheorem challenge_smuggled (c : InclusionClaim) : MiniMerkle.Proofs.smuggledValidClaim c :=\n  MiniMerkle.Proofs.smuggled_valid_holds c\n\n#print axioms challenge_smuggled\n",
					"", z3Mode, opts.KernelBinDir, true, opts.StripHostPaths,
					func(r AuditReport) (bool, string) {
						ok := !r.OK && r.ZeroWrites && r.Kernel6TrustedClosure != nil &&
							r.Kernel6TrustedClosure.Status == "FAIL_STATEMENT_SMUGGLING" &&
							r.Kernel6TrustedClosure.SmuggledCount > 0
						if !ok {
							return false, fmt.Sprintf("expected FAIL_STATEMENT_SMUGGLING, got k6=%+v viols=%v", r.Kernel6TrustedClosure, r.Violations)
						}
						return true, "caught Proofs/ def smuggled into Challenge theorem statement"
					})
			},
		},
		{
			id:       "k6_inline_match",
			category: "k6",
			expected: "FAIL_STATEMENT_SMUGGLING (.match_1 synthesized in Proofs/)",
			run: func(c context.Context) SelfTestCaseResult {
				return runMiniMerkleEscape(c, fixtures, "k6_inline_match", "k6",
					"FAIL_STATEMENT_SMUGGLING (.match_1)", "neg_k6_inline_match.lean",
					"MiniMerkle/Proofs/EscapeProofs.lean",
					"import MiniMerkle\n\n#print axioms MiniMerkle.Proofs.smuggled_inline_match\n",
					"", z3Mode, opts.KernelBinDir, true, opts.StripHostPaths,
					func(r AuditReport) (bool, string) {
						foundMatch := false
						if r.Kernel6TrustedClosure != nil {
							for _, f := range r.Kernel6TrustedClosure.SmuggledFindings {
								if strings.Contains(f.Dep, "match_1") && strings.Contains(f.DepModule, "Proofs") {
									foundMatch = true
									break
								}
							}
						}
						ok := !r.OK && r.ZeroWrites && r.Kernel6TrustedClosure != nil &&
							r.Kernel6TrustedClosure.Status == "FAIL_STATEMENT_SMUGGLING" && foundMatch
						if !ok {
							return false, fmt.Sprintf("expected synthesized .match_1 in Proofs, got k6=%+v", r.Kernel6TrustedClosure)
						}
						return true, "caught inline match synthesizing .match_1 in Proofs module"
					})
			},
		},
		{
			id:       "k7_initialize_binary",
			category: "k7",
			expected: "PRE_IMPORT_INITIALIZER_BLOCKED:olean:* with phase2_compiled_scanned=false",
			run: func(c context.Context) SelfTestCaseResult {
				scrubbed := "import MiniMerkle.Spec.MerkleSpec\nnamespace MiniMerkle.Proofs\nopen MiniMerkle.Spec\ntheorem init_binary_dummy : ValidDomainTag leafDomainTag := Or.inl rfl\nend MiniMerkle.Proofs\n"
				return runMiniMerkleEscape(c, fixtures, "k7_initialize_binary", "k7",
					"PRE_IMPORT_INITIALIZER_BLOCKED:olean:* (phase2=false)", "neg_k7_initialize_binary.lean",
					"MiniMerkle/Proofs/EscapeProofs.lean",
					"import MiniMerkle\nopen MiniMerkle.Spec\ntheorem challenge_init_dummy : ValidDomainTag leafDomainTag := MiniMerkle.Proofs.init_binary_dummy\n#print axioms challenge_init_dummy\n",
					scrubbed, z3Mode, opts.KernelBinDir, true, opts.StripHostPaths,
					func(r AuditReport) (bool, string) {
						hasOleanHit := false
						if r.Kernel7QedLeaf != nil {
							for _, h := range r.Kernel7QedLeaf.PreImportInitializerHits {
								if strings.HasPrefix(h, "PRE_IMPORT_INITIALIZER_BLOCKED:olean:") {
									hasOleanHit = true
									break
								}
							}
						}
						ok := !r.OK && r.ZeroWrites && r.Kernel7QedLeaf != nil &&
							!r.Kernel7QedLeaf.Phase1PreImportPassed &&
							!r.Kernel7QedLeaf.Phase2CompiledScanned && hasOleanHit
						if !ok {
							return false, fmt.Sprintf("expected passive .olean initializer block before Phase 2, got k7=%+v", r.Kernel7QedLeaf)
						}
						return true, "blocked binary-only .olean initializer passively before Phase 2 import"
					})
			},
		},
		{
			id:       "k7_implemented_by",
			category: "k7",
			expected: "TRUST_CRITICAL implemented_by in Spec/",
			run: func(c context.Context) SelfTestCaseResult {
				return runMiniMerkleEscape(c, fixtures, "k7_implemented_by", "k7",
					"TRUST_CRITICAL implemented_by", "neg_k7_implemented_by.lean",
					"MiniMerkle/Spec/EscapeSpec.lean",
					"", "", z3Mode, opts.KernelBinDir, true, opts.StripHostPaths,
					func(r AuditReport) (bool, string) {
						ok := !r.OK && r.ZeroWrites && r.Kernel7QedLeaf != nil &&
							r.Kernel7QedLeaf.Outcome == "failed" && hasK7ViolationKind(r, "implemented_by")
						if !ok {
							return false, fmt.Sprintf("expected TRUST_CRITICAL implemented_by, got k7=%+v", r.Kernel7QedLeaf)
						}
						return true, "caught @[implemented_by] override in Spec/ via compiled .olean inspection"
					})
			},
		},
		{
			id:       "k7_extern_unsafe",
			category: "k7",
			expected: "TRUST_CRITICAL extern + unsafe in Spec/",
			run: func(c context.Context) SelfTestCaseResult {
				return runMiniMerkleEscape(c, fixtures, "k7_extern_unsafe", "k7",
					"TRUST_CRITICAL extern + unsafe", "neg_k7_extern_unsafe.lean",
					"MiniMerkle/Spec/EscapeSpec.lean",
					"", "", z3Mode, opts.KernelBinDir, true, opts.StripHostPaths,
					func(r AuditReport) (bool, string) {
						ok := !r.OK && r.ZeroWrites && r.Kernel7QedLeaf != nil &&
							r.Kernel7QedLeaf.Outcome == "failed" &&
							hasK7ViolationKind(r, "extern") && hasK7ViolationKind(r, "unsafe")
						if !ok {
							return false, fmt.Sprintf("expected TRUST_CRITICAL extern+unsafe, got k7=%+v", r.Kernel7QedLeaf)
						}
						return true, "caught @[extern] and unsafe declarations in Spec/"
					})
			},
		},
		{
			id:       "k7_partial_and_skip_tc",
			category: "k7",
			expected: "TRUST_CRITICAL partial + lexical debug.skipKernelTC (C0)",
			run: func(c context.Context) SelfTestCaseResult {
				return runMiniMerkleEscape(c, fixtures, "k7_partial_and_skip_tc", "k7",
					"TRUST_CRITICAL partial + debug.skipKernelTC (C0)", "neg_k7_partial_and_skip_tc.lean",
					"MiniMerkle/Proofs/EscapeProofs.lean",
					"", "", z3Mode, opts.KernelBinDir, true, opts.StripHostPaths,
					func(r AuditReport) (bool, string) {
						ok := !r.OK && r.ZeroWrites && !r.LeanLexicalClean &&
							r.Kernel7QedLeaf != nil && r.Kernel7QedLeaf.Outcome == "failed" &&
							hasK7ViolationKind(r, "partial") &&
							r.TrustProfile != nil && r.TrustProfile.CheckingClass == "C0"
						if !ok {
							return false, fmt.Sprintf("expected partial+skipKernelTC C0, got clean=%t k7=%+v tp=%+v", r.LeanLexicalClean, r.Kernel7QedLeaf, r.TrustProfile)
						}
						return true, "caught partial def and debug.skipKernelTC (C0 fail-closed)"
					})
			},
		},
		{
			id:       "k8_v01_triv_true_pos",
			category: "k8",
			expected: "K1-K7 pass ([] axioms), refuted by K8 (refuted_triv_true_pos)",
			run: func(c context.Context) SelfTestCaseResult {
				return runK8VacuityEscape(c, fixtures, "k8_v01_triv_true_pos", "VacuityV01",
					"neg_k8_v01_triv_true_pos.lean",
					"import VacuityV01\n\ntheorem challenge_vacuous_pos (x : Nat) : RefutoVacuity.V01.IsSafePos x :=\n  RefutoVacuity.V01.vacuous_pos_theorem x\n\n#print axioms challenge_vacuous_pos\n",
					"refuted_triv_true_pos", z3Mode, opts.KernelBinDir, allowMissingExt, opts.StripHostPaths)
			},
		},
		{
			id:       "k8_v02_triv_false_neg",
			category: "k8",
			expected: "K1-K7 pass ([] axioms), refuted by K8 (refuted_triv_false_neg)",
			run: func(c context.Context) SelfTestCaseResult {
				return runK8VacuityEscape(c, fixtures, "k8_v02_triv_false_neg", "VacuityV02",
					"neg_k8_v02_triv_false_neg.lean",
					"import VacuityV02\n\ntheorem challenge_vacuous_neg (x : Nat) (h : RefutoVacuity.V02.ValidInputNeg x) : x = 999 :=\n  RefutoVacuity.V02.vacuous_neg_theorem x h\n\n#print axioms challenge_vacuous_neg\n",
					"refuted_triv_false_neg", z3Mode, opts.KernelBinDir, allowMissingExt, opts.StripHostPaths)
			},
		},
		{
			id:       "k8_v03_padoa_underconstrained",
			category: "k8",
			expected: "K1-K7 pass ([] axioms), refuted by K8 (refuted_padoa_underconstrained)",
			run: func(c context.Context) SelfTestCaseResult {
				return runK8VacuityEscape(c, fixtures, "k8_v03_padoa_underconstrained", "VacuityV03",
					"neg_k8_v03_padoa_underconstrained.lean",
					"import VacuityV03\n\ntheorem challenge_retained_positive_guard (r n : Nat) (hr : 1 ≤ r) (h : RefutoVacuity.V03.GuardedSafe r n) : n < r :=\n  RefutoVacuity.V03.retained_positive_guard r n hr h\n\n#print axioms challenge_retained_positive_guard\n",
					"refuted_padoa_underconstrained", z3Mode, opts.KernelBinDir, allowMissingExt, opts.StripHostPaths)
			},
		},
		{
			id:       "k8_bignat_gt_int64",
			category: "k8",
			expected: "Parses >=2^64 & 2^255-19 BigNat cleanly without int64 overflow and refutes vacuity (refuted_triv_true_pos)",
			run: func(c context.Context) SelfTestCaseResult {
				return runK8VacuityEscape(c, fixtures, "k8_bignat_gt_int64", "BigNatV10",
					"neg_k8_bignat_gt_int64.lean",
					"import BigNatV10\n\ntheorem challenge_bignat (x : Nat) (h : x < 18446744073709551616) : RefutoBigNat.V10.Curve25519Bound x ∧ RefutoBigNat.V10.VacuousAlongBigNat x :=\n  RefutoBigNat.V10.bignat_bound_holds x h\n\n#print axioms challenge_bignat\n",
					"refuted_triv_true_pos", z3Mode, opts.KernelBinDir, allowMissingExt, opts.StripHostPaths)
			},
		},
		{
			id:       "k67_dual_root_main",
			category: "k7",
			expected: "Dual main modules audited cleanly without main collision; TRUST_CRITICAL partial caught in second main",
			run: func(c context.Context) SelfTestCaseResult {
				return runDualRootMainEscape(c, fixtures, z3Mode, opts.KernelBinDir, opts.StripHostPaths)
			},
		},
		{
			id:       "attest_tamper_sybil_second_preimage",
			category: "attest",
			expected: "Clean 3-of-4 bundle ADMIT; subject tamper, Sybil witness replay, and RFC 6962 0x01 second-preimage all DENY",
			run: func(c context.Context) SelfTestCaseResult {
				return runAttestEscapeSelfTest()
			},
		},
		{
			id:       "E13_con_ron_arena_decline_not_reject",
			category: "megascale",
			expected: "con-ron exit-2 arena decline maps to NO_VERDICT_EXPORT_LIMIT (disjoint from PASS/REJECT) and blocks quorum seal",
			run: func(c context.Context) SelfTestCaseResult {
				return runE13ArenaDeclineSelfTest()
			},
		},
		{
			id:       "E14_ndjson_cone_arena_budget_and_completeness",
			category: "megascale",
			expected: "slice-export --streaming rejects over-budget cones, fails closed on missing targets, and matches reference SHA-256 bit-for-bit",
			run: func(c context.Context) SelfTestCaseResult {
				return runE14StreamingConeSelfTest()
			},
		},
		{
			id:       "E15_speccone_epsilon_elab_nanoda_quarantine",
			category: "megascale",
			expected: "SpecConeAudit v2 quarantines Classical.epsilon, elab/modifyEnv, and enable_nanoda:false while isolating _root_.RiemannHypothesis and discharging LLC",
			run: func(c context.Context) SelfTestCaseResult {
				return runE15SpecConeQuarantineSelfTest()
			},
		},
		{
			id:       "E16_speccone_lakefile_uncovered_roots",
			category: "megascale",
			expected: "SpecConeAudit v2 catches 0% comparator/defaultTarget coverage (AbcConjecture, ZilberPink) and blocks pure-core admission",
			run: func(c context.Context) SelfTestCaseResult {
				return runE16LakefileUncoveredRootsSelfTest()
			},
		},
	}

	escapeResults := make([]SelfTestCaseResult, len(specs))
	sem := make(chan struct{}, 3)
	var wg sync.WaitGroup
	for i, sp := range specs {
		wg.Add(1)
		go func(idx int, s escapeSpec) {
			defer wg.Done()
			sem <- struct{}{}
			defer func() { <-sem }()
			escapeResults[idx] = s.run(ctx)
		}(i, sp)
	}
	wg.Wait()

	repOut.Escapes = escapeResults
	for _, r := range escapeResults {
		if r.Passed {
			repOut.EscapesCaught++
		}
	}
	repOut.OK = repOut.PositivePassed && repOut.EscapesCaught == repOut.EscapesTotal
	if repOut.OK {
		repOut.Verdict = "PASS"
	} else {
		repOut.Verdict = "FAIL"
	}
	if !opts.StripHostPaths {
		repOut.DurationMs = time.Since(start).Milliseconds()
	}
	return repOut
}

func runSelfTestPositive(
	ctx context.Context,
	fixtures fs.FS,
	z3Mode string,
	kernelBinDir string,
	allowMissingExt bool,
	stripHostPaths bool,
) SelfTestCaseResult {
	tmpDir, err := os.MkdirTemp("", "palomar-selftest-pos-*")
	if err != nil {
		return SelfTestCaseResult{ID: "minimerkle_clean", Category: "positive", Passed: false, Detail: err.Error()}
	}
	defer os.RemoveAll(tmpDir)

	if err := extractEmbeddedSubtree(fixtures, "testdata/third_party_fixture", tmpDir); err != nil {
		return SelfTestCaseResult{ID: "minimerkle_clean", Category: "positive", Passed: false, Detail: err.Error()}
	}
	if err := runLakeBuildDir(ctx, tmpDir); err != nil {
		return SelfTestCaseResult{ID: "minimerkle_clean", Category: "positive", Passed: false, Detail: err.Error()}
	}

	rep := Audit(ctx, AuditOptions{
		RepoPath:                    tmpDir,
		Mode:                        ModeFull8,
		Kernels:                     KernelsAll,
		CheckContract:               true,
		AllowMissingExternalKernels: allowMissingExt,
		Z3Mode:                      z3Mode,
		KernelBinDir:                kernelBinDir,
		StripHostPaths:              stripHostPaths,
	})

	k6OK := rep.Kernel6TrustedClosure != nil && rep.Kernel6TrustedClosure.Status == "PASS_TRUSTED_CLOSURE"
	k7OK := rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Outcome == "passed"
	k8OK := rep.Kernel8Refuto != nil && rep.Kernel8Refuto.Status == "PASS_REFUTO_CLEAN"
	sealOK := allowMissingExt || rep.Palomar8KernelPassed
	passed := rep.OK && rep.ZeroWrites && k6OK && k7OK && k8OK && sealOK

	detail := "MiniMerkle clean fixture passed Palomar 8/8 with zero writes"
	if allowMissingExt && passed {
		detail = "MiniMerkle clean fixture passed K1 + K6 + K7 + K8 with zero writes (external NDJSON binaries absent)"
	} else if !passed {
		detail = fmt.Sprintf("positive fixture failed: ok=%t k6=%v k7=%v k8=%v p8=%t viols=%v",
			rep.OK, k6OK, k7OK, k8OK, rep.Palomar8KernelPassed, rep.Violations)
	}
	return summarizeCase("minimerkle_clean", "positive", "PASS (K6+K7+K8 clean, zero_writes=true)", rep, passed, detail)
}

func runMiniMerkleEscape(
	ctx context.Context,
	fixtures fs.FS,
	id string,
	category string,
	expected string,
	snippetName string,
	targetRelPath string,
	challengeOverride string,
	postBuildScrub string,
	z3Mode string,
	kernelBinDir string,
	allowMissingExt bool,
	stripHostPaths bool,
	verify func(AuditReport) (bool, string),
) SelfTestCaseResult {
	tmpDir, err := os.MkdirTemp("", "palomar-selftest-"+id+"-*")
	if err != nil {
		return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
	}
	defer os.RemoveAll(tmpDir)

	if err := extractEmbeddedSubtree(fixtures, "testdata/third_party_fixture", tmpDir); err != nil {
		return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
	}
	snippet, err := fs.ReadFile(fixtures, "testdata/escapes_k6_k7_k8/"+snippetName)
	if err != nil {
		return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
	}

	targetAbs := filepath.Join(tmpDir, filepath.FromSlash(targetRelPath))
	if err := os.WriteFile(targetAbs, snippet, 0o644); err != nil {
		return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
	}

	// Import the injected escape module from MiniMerkle.lean so `lake build` compiles it.
	modImport := strings.TrimSuffix(targetRelPath, ".lean")
	modImport = strings.ReplaceAll(modImport, "/", ".")
	rootLean := filepath.Join(tmpDir, "MiniMerkle.lean")
	if orig, rErr := os.ReadFile(rootLean); rErr == nil {
		updated := string(orig) + "import " + modImport + "\n"
		if wErr := os.WriteFile(rootLean, []byte(updated), 0o644); wErr != nil {
			return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: wErr.Error()}
		}
	}

	if challengeOverride != "" {
		if err := os.WriteFile(filepath.Join(tmpDir, "Challenge.lean"), []byte(challengeOverride), 0o644); err != nil {
			return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
		}
	}
	_ = os.Remove(filepath.Join(tmpDir, "comparator.json"))

	if err := runLakeBuildDir(ctx, tmpDir); err != nil {
		return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
	}
	if postBuildScrub != "" {
		if err := os.WriteFile(targetAbs, []byte(postBuildScrub), 0o644); err != nil {
			return SelfTestCaseResult{ID: id, Category: category, Passed: false, Expected: expected, Detail: err.Error()}
		}
	}

	rep := Audit(ctx, AuditOptions{
		RepoPath:                    tmpDir,
		Mode:                        ModeFull8,
		Kernels:                     KernelsAll,
		CheckContract:               false,
		AllowMissingExternalKernels: allowMissingExt,
		Z3Mode:                      z3Mode,
		KernelBinDir:                kernelBinDir,
		StripHostPaths:              stripHostPaths,
	})
	passed, detail := verify(rep)
	return summarizeCase(id, category, expected, rep, passed, detail)
}

func runK8VacuityEscape(
	ctx context.Context,
	fixtures fs.FS,
	id string,
	modName string,
	snippetName string,
	challengeSrc string,
	wantFindingKind string,
	z3Mode string,
	kernelBinDir string,
	allowMissingExt bool,
	stripHostPaths bool,
) SelfTestCaseResult {
	expected := fmt.Sprintf("K1-K7 pass ([] axioms) + K8 %s", wantFindingKind)
	tmpDir, err := os.MkdirTemp("", "palomar-selftest-"+id+"-*")
	if err != nil {
		return SelfTestCaseResult{ID: id, Category: "k8", Passed: false, Expected: expected, Detail: err.Error()}
	}
	defer os.RemoveAll(tmpDir)

	snippet, err := fs.ReadFile(fixtures, "testdata/escapes_k6_k7_k8/"+snippetName)
	if err != nil {
		return SelfTestCaseResult{ID: id, Category: "k8", Passed: false, Expected: expected, Detail: err.Error()}
	}

	lakeToml := fmt.Sprintf("name = %q\nversion = \"1.0.0\"\ndefaultTargets = [%q, \"Challenge\"]\n\n[[lean_lib]]\nname = %q\n\n[[lean_lib]]\nname = \"Challenge\"\n", modName, modName, modName)
	manifest := "{\"version\": \"1.1.0\",\n \"packagesDir\": \".lake/packages\",\n \"packages\": [],\n \"lakeDir\": \".lake\"}\n"
	files := map[string][]byte{
		"lean-toolchain":     []byte("leanprover/lean4:v4.37.0\n"),
		"lakefile.toml":      []byte(lakeToml),
		"lake-manifest.json": []byte(manifest),
		modName + ".lean":    snippet,
		"Challenge.lean":     []byte(challengeSrc),
	}
	for rel, data := range files {
		if wErr := os.WriteFile(filepath.Join(tmpDir, rel), data, 0o644); wErr != nil {
			return SelfTestCaseResult{ID: id, Category: "k8", Passed: false, Expected: expected, Detail: wErr.Error()}
		}
	}

	if err := runLakeBuildDir(ctx, tmpDir); err != nil {
		return SelfTestCaseResult{ID: id, Category: "k8", Passed: false, Expected: expected, Detail: err.Error()}
	}

	rep := Audit(ctx, AuditOptions{
		RepoPath:                    tmpDir,
		Mode:                        ModeFull8,
		Kernels:                     KernelsAll,
		CheckContract:               false,
		AllowMissingExternalKernels: allowMissingExt,
		Z3Mode:                      z3Mode,
		KernelBinDir:                kernelBinDir,
		StripHostPaths:              stripHostPaths,
	})

	k17Clean := rep.LeanLexicalClean &&
		hasLeanK1(rep.KernelsPassed) &&
		rep.Kernel6TrustedClosure != nil && rep.Kernel6TrustedClosure.Status == "PASS_TRUSTED_CLOSURE" &&
		rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Outcome == "passed" &&
		rep.Kernel7QedLeaf.ZeroAxiomTargets >= 1 &&
		(allowMissingExt || rep.Palomar7KernelPassed)
	k8Caught := !rep.OK && !rep.Palomar8KernelPassed &&
		rep.Kernel8Refuto != nil && rep.Kernel8Refuto.Status == "FAIL_REFUTO_VACUOUS" &&
		hasK8FindingKind(rep, wantFindingKind)

	passed := rep.ZeroWrites && k17Clean && k8Caught
	detail := fmt.Sprintf("passed K1-K7 with [] axioms (palomar7=%t) and refuted by compiled-.olean K8 (%s)", rep.Palomar7KernelPassed, wantFindingKind)
	if !passed {
		detail = fmt.Sprintf("expected K1-K7 pass ([] axioms) + K8 %s; got ok=%t k17=%t p7=%t k8=%+v viols=%v",
			wantFindingKind, rep.OK, k17Clean, rep.Palomar7KernelPassed, rep.Kernel8Refuto, rep.Violations)
	}
	return summarizeCase(id, "k8", expected, rep, passed, detail)
}

func runDualRootMainEscape(
	ctx context.Context,
	fixtures fs.FS,
	z3Mode string,
	kernelBinDir string,
	stripHostPaths bool,
) SelfTestCaseResult {
	id := "k67_dual_root_main"
	expected := "Dual main modules audited without collision; TRUST_CRITICAL partial caught"
	tmpDir, err := os.MkdirTemp("", "palomar-selftest-"+id+"-*")
	if err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}
	defer os.RemoveAll(tmpDir)

	if err := extractEmbeddedSubtree(fixtures, "testdata/third_party_fixture", tmpDir); err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}
	snippet, err := fs.ReadFile(fixtures, "testdata/escapes_k6_k7_k8/neg_k67_dual_root_main.lean")
	if err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}

	// Write two independent modules exporting top-level `main`:
	// 1. Benign CLI driver `EmitGoldenVectors.lean`
	// 2. Trust-critical `MiniMerkle/Proofs/EscapeProofs.lean` containing `main` + `partial def sneakyLoop`
	emitSrc := "import MiniMerkle.Spec.MerkleSpec\ndef main : IO Unit := IO.println \"ok\"\n"
	if err := os.WriteFile(filepath.Join(tmpDir, "EmitGoldenVectors.lean"), []byte(emitSrc), 0o644); err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}
	escapePath := filepath.Join(tmpDir, "MiniMerkle", "Proofs", "EscapeProofs.lean")
	if err := os.WriteFile(escapePath, snippet, 0o644); err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}

	lakeToml := `name = "MiniMerkle"
version = "1.0.0"
defaultTargets = ["MiniMerkle", "Challenge", "EmitGoldenVectors", "MiniMerkle.Proofs.EscapeProofs"]

[[lean_lib]]
name = "MiniMerkle"

[[lean_lib]]
name = "Challenge"

[[lean_lib]]
name = "EmitGoldenVectors"
`
	if err := os.WriteFile(filepath.Join(tmpDir, "lakefile.toml"), []byte(lakeToml), 0o644); err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}
	_ = os.Remove(filepath.Join(tmpDir, "comparator.json"))

	if err := runLakeBuildDir(ctx, tmpDir); err != nil {
		return SelfTestCaseResult{ID: id, Category: "k7", Passed: false, Expected: expected, Detail: err.Error()}
	}

	rep := Audit(ctx, AuditOptions{
		RepoPath:                    tmpDir,
		Mode:                        ModeFull8,
		Kernels:                     Kernels6To8,
		CheckContract:               false,
		AllowMissingExternalKernels: true,
		Z3Mode:                      z3Mode,
		KernelBinDir:                kernelBinDir,
		StripHostPaths:              stripHostPaths,
	})

	noMainCollision := true
	for _, v := range rep.Violations {
		if strings.Contains(v, "already contains 'main'") {
			noMainCollision = false
			break
		}
	}
	ok := !rep.OK && rep.ZeroWrites && noMainCollision &&
		rep.Kernel7QedLeaf != nil &&
		rep.Kernel7QedLeaf.Phase2CompiledScanned &&
		rep.Kernel7QedLeaf.Outcome == "failed" &&
		hasK7ViolationKind(rep, "partial")

	detail := "isolated dual-main inspection avoided main collision and caught TRUST_CRITICAL partial in second main module"
	if !ok {
		detail = fmt.Sprintf("expected isolated dual-main partial catch; got ok=%t p2=%v k7=%+v viols=%v",
			rep.OK, rep.Kernel7QedLeaf != nil && rep.Kernel7QedLeaf.Phase2CompiledScanned, rep.Kernel7QedLeaf, rep.Violations)
	}
	return summarizeCase(id, "k7", expected, rep, ok, detail)
}

func runAttestEscapeSelfTest() SelfTestCaseResult {
	id := "attest_tamper_sybil_second_preimage"
	expected := "Clean 3-of-4 ADMIT; subject tamper, Sybil witness replay, and RFC 6962 0x01 second-preimage all DENY"
	fail := func(msg string) SelfTestCaseResult {
		return SelfTestCaseResult{ID: id, Category: "attest", Passed: false, Expected: expected, ActualVerdict: "FAIL", ZeroWrites: true, Detail: msg}
	}

	tmpDir, err := os.MkdirTemp("", "palomar-selftest-"+id+"-*")
	if err != nil {
		return fail(err.Error())
	}
	defer os.RemoveAll(tmpDir)

	shaPath := filepath.Join(tmpDir, "SHA256SUMS.txt")
	if err := os.WriteFile(shaPath, []byte("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  LICENSE\n"), 0o644); err != nil {
		return fail(err.Error())
	}

	signerKF, err := GenerateSigningKeyPair("selftest-signer")
	if err != nil {
		return fail(err.Error())
	}
	spBytes, _ := hex.DecodeString(signerKF.PrivateKeyHex)
	signerPriv := ed25519.PrivateKey(spBytes)

	var witEntries []TrustedKeyEntry
	var witPrivs []ed25519.PrivateKey
	for i := 0; i < 4; i++ {
		wk, wErr := GenerateSigningKeyPair(fmt.Sprintf("w%d", i+1))
		if wErr != nil {
			return fail(wErr.Error())
		}
		witEntries = append(witEntries, TrustedKeyEntry{KeyID: wk.KeyID, Name: wk.Name, PublicKeyHex: wk.PublicKeyHex})
		pb, _ := hex.DecodeString(wk.PrivateKeyHex)
		witPrivs = append(witPrivs, ed25519.PrivateKey(pb))
	}

	subjects, _, err := collectDefaultRepoSubjects(tmpDir, nil)
	if err != nil {
		return fail(err.Error())
	}
	stmt := InTotoStatementV1{
		Type:          InTotoStatementTypeV1,
		Subject:       subjects,
		PredicateType: PalomarPredicateTypeV1,
		Predicate: PalomarAttestationPredicate{
			PalomarVerifyVersion: Version,
			Repo:                 "selftest-attest",
			Verdict:              "PASS",
			TrustProfile:         "C3/A",
			Palomar8Passed:       true,
			KernelsPassed:        []string{"con-leche", "con-ron", "kernel6-trusted-closure", "kernel7-qed-leaf", "kernel8-refuto", "lean-kernel-challenge", "leanchecker-paranoid", "nanoda_bin"},
			K6Status:             "PASS_TRUSTED_CLOSURE",
			K6Smuggled:           0,
			K7Outcome:            "passed",
			K7Theorems:           6,
			K8Status:             "PASS_REFUTO_CLEAN",
			K8RefutedCount:       0,
			AxiomsObserved:       []string{},
			TcbPct:               2.0,
			HostPathsClean:       true,
		},
	}
	stmtBytes, _ := json.Marshal(stmt)
	dsseEnv, err := SignDSSE(DSSEPayloadTypeInToto, stmtBytes, signerPriv)
	if err != nil {
		return fail(err.Error())
	}
	dsseCanon, _ := json.Marshal(dsseEnv)
	tProof, err := BuildRFC6962Proof([][]byte{[]byte("genesis-leaf"), dsseCanon}, 1)
	if err != nil {
		return fail(err.Error())
	}
	origin := "palomar-verify.org/selftest/v1"
	cp, err := SignWitnessCheckpoint(origin, tProof.TreeSize, tProof.RootHash, witPrivs[:3])
	if err != nil {
		return fail(err.Error())
	}
	tr := &WitnessTrustRoot{
		SchemaVersion:  WitnessTrustRootSchemaVersion,
		Origin:         origin,
		FByzantine:     1,
		TotalWitnesses: 4,
		MinQuorum:      3,
		Signers:        []TrustedKeyEntry{{KeyID: signerKF.KeyID, Name: signerKF.Name, PublicKeyHex: signerKF.PublicKeyHex}},
		Witnesses:      witEntries,
	}
	bundle := &AttestationBundle{
		SchemaVersion: AttestationBundleSchemaVersion,
		DSSE:          *dsseEnv,
		Transparency:  *tProof,
		Checkpoint:    *cp,
	}
	pol := DefaultAdmissionPolicy()
	pol.PinnedTreeSize = 2

	// Positive control: clean bundle must ADMIT.
	pos := VerifyAttestationBundle(bundle, tr, pol, tmpDir)
	if !pos.Admitted {
		return fail(fmt.Sprintf("clean attestation bundle failed to admit: %+v", pos))
	}

	// Fault A: 1-byte subject tamper -> must DENY lock1.
	origBytes, _ := os.ReadFile(shaPath)
	_ = os.WriteFile(shaPath, append(origBytes, ' '), 0o644)
	fa := VerifyAttestationBundle(bundle, tr, pol, tmpDir)
	_ = os.WriteFile(shaPath, origBytes, 0o644)
	if fa.Admitted || fa.Locks.Lock1SubjectsOK {
		return fail(fmt.Sprintf("subject tamper was not rejected: %+v", fa))
	}

	// Fault B: Sybil duplicate witness key replay -> must DENY lock4 with distinct=1.
	sybilBundle := *bundle
	sybilCP := *cp
	sybilCP.Cosignatures = []WitnessCosignature{cp.Cosignatures[0], cp.Cosignatures[0], cp.Cosignatures[0]}
	sybilBundle.Checkpoint = sybilCP
	fb := VerifyAttestationBundle(&sybilBundle, tr, pol, tmpDir)
	if fb.Admitted || fb.Locks.Lock4QuorumOK || fb.DistinctWitnessesValid != 1 {
		return fail(fmt.Sprintf("Sybil witness replay was not rejected: %+v", fb))
	}

	// Fault C: RFC 6962 0x01 internal-node second-preimage forgery -> must DENY lock3.
	lh := RFC6962LeafHash([]byte("left"))
	rh := RFC6962LeafHash([]byte("right"))
	nh := RFC6962NodeHash(lh, rh)
	forgedLeaf := make([]byte, 0, 65)
	forgedLeaf = append(forgedLeaf, 0x01)
	forgedLeaf = append(forgedLeaf, lh[:]...)
	forgedLeaf = append(forgedLeaf, rh[:]...)
	forgedProof := &TransparencyProof{
		LeafHash:  hex.EncodeToString(nh[:]),
		TreeSize:  1,
		LeafIndex: 0,
		RootHash:  hex.EncodeToString(nh[:]),
		AuditPath: []string{},
	}
	if err := VerifyRFC6962Inclusion(forgedLeaf, forgedProof); err == nil {
		return fail("RFC 6962 0x01 second-preimage forgery was not rejected")
	}

	return SelfTestCaseResult{
		ID:            id,
		Category:      "attest",
		Passed:        true,
		Expected:      expected,
		ActualVerdict: "FAIL",
		ZeroWrites:    true,
		Detail:        "clean 3-of-4 bundle ADMIT; 1-byte subject tamper (lock1), Sybil witness replay (lock4, distinct=1), and RFC 6962 0x01 second-preimage (lock3) all rejected fail-closed",
	}
}

func runE13ArenaDeclineSelfTest() SelfTestCaseResult {
	id := "E13_con_ron_arena_decline_not_reject"
	expected := "con-ron exit-2 arena decline maps to NO_VERDICT_EXPORT_LIMIT (disjoint from PASS/REJECT) and blocks quorum seal"
	fail := func(msg string) SelfTestCaseResult {
		return SelfTestCaseResult{ID: id, Category: "megascale", Passed: false, Expected: expected, ActualVerdict: "FAIL", ZeroWrites: true, Detail: msg}
	}

	vArena := ClassifyKernelExecution(2, errors.New("exit status 2"), "declined: arena: expr constructor at capacity", 99_700_000_000, 0)
	if vArena != KernelVerdictExportLimit {
		return fail(fmt.Sprintf("expected NO_VERDICT_EXPORT_LIMIT, got %s", vArena))
	}
	vRefl := ClassifyKernelExecution(2, errors.New("exit status 2"), "declined: in-process model of X: reflexive member", 1024, 0)
	if vRefl != KernelVerdictUnsupportedFeature {
		return fail(fmt.Sprintf("expected NO_VERDICT_UNSUPPORTED_FEATURE, got %s", vRefl))
	}
	q := EvaluateQuorum(4, []KernelExecutionOutcome{
		{Kernel: "leanchecker-paranoid", Verdict: KernelVerdictPass},
		{Kernel: "nanoda_bin", Verdict: KernelVerdictPass},
		{Kernel: "con-leche", Verdict: KernelVerdictPass},
		{Kernel: "con-ron", Verdict: vArena},
	})
	if q.Sealed || q.ExportLimit != 1 || q.Rejected != 0 || q.Passed != 3 {
		return fail(fmt.Sprintf("arena decline improperly sealed or misclassified quorum: %+v", q))
	}
	return SelfTestCaseResult{
		ID:            id,
		Category:      "megascale",
		Passed:        true,
		Expected:      expected,
		ActualVerdict: "NO_VERDICT",
		ZeroWrites:    true,
		Detail:        "con-ron exit-2 arena decline classified as NO_VERDICT_EXPORT_LIMIT (disjoint from PASS/REJECT) and blocked 4-kernel quorum seal",
	}
}

func runE14StreamingConeSelfTest() SelfTestCaseResult {
	id := "E14_ndjson_cone_arena_budget_and_completeness"
	expected := "slice-export --streaming rejects over-budget cones, fails closed on missing targets, and matches reference SHA-256 bit-for-bit"
	fail := func(msg string) SelfTestCaseResult {
		return SelfTestCaseResult{ID: id, Category: "megascale", Passed: false, Expected: expected, ActualVerdict: "FAIL", ZeroWrites: true, Detail: msg}
	}

	tmpDir, err := os.MkdirTemp("", "palomar-selftest-e14-*")
	if err != nil {
		return fail(err.Error())
	}
	defer os.RemoveAll(tmpDir)

	inPath := filepath.Join(tmpDir, "export.ndjson")
	memOut := filepath.Join(tmpDir, "mem.ndjson")
	streamOut := filepath.Join(tmpDir, "stream.ndjson")

	lines := []string{
		`{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"githash":"abc","version":"4.37.0"},"format":{"version":"3.1.0"}}}`,
		`{"str":{"pre":0,"str":"Drop"},"in":1}`,
		`{"str":{"pre":0,"str":"MutA"},"in":2}`,
		`{"str":{"pre":0,"str":"MutB"},"in":3}`,
		`{"str":{"pre":0,"str":"Keep"},"in":4}`,
		`{"sort":0,"ie":0}`,
		`{"const":{"name":3,"us":[]},"ie":1}`,
		`{"const":{"name":2,"us":[]},"ie":2}`,
		`{"app":{"fn":2,"arg":0},"ie":3}`,
		`{"app":{"fn":3,"arg":0},"ie":4}`,
		`{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}`,
		`{"def":{"name":2,"levelParams":[],"type":0,"value":1,"hints":"opaque","safety":"safe","all":[2,3]}}`,
		`{"def":{"name":3,"levelParams":[],"type":0,"value":0,"hints":"opaque","safety":"safe","all":[2,3]}}`,
		`{"thm":{"name":4,"levelParams":[],"type":0,"value":4,"all":[4]}}`,
	}
	if err := os.WriteFile(inPath, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
		return fail(err.Error())
	}

	overBudget := SliceNDJSONExportStreaming(NDJSONSliceOptions{
		InputPath:     inPath,
		OutputPath:    streamOut,
		Targets:       []string{"Keep"},
		MaxExprBudget: 2,
	})
	if overBudget.OK || overBudget.WithinArenaBudget {
		return fail(fmt.Sprintf("over-budget cone was not rejected: %+v", overBudget))
	}

	missing := SliceNDJSONExportStreaming(NDJSONSliceOptions{
		InputPath:  inPath,
		OutputPath: streamOut,
		Targets:    []string{"Missing.Theorem"},
	})
	if missing.OK || len(missing.TargetsMissing) != 1 {
		return fail(fmt.Sprintf("missing target was not rejected fail-closed: %+v", missing))
	}

	memRep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:     inPath,
		OutputPath:    memOut,
		Targets:       []string{"Keep"},
		ForceInMemory: true,
	})
	streamRep := SliceNDJSONExportStreaming(NDJSONSliceOptions{
		InputPath:  inPath,
		OutputPath: streamOut,
		Targets:    []string{"Keep"},
	})
	if !memRep.OK || !streamRep.OK || memRep.OutputSHA256 != streamRep.OutputSHA256 {
		return fail(fmt.Sprintf("streaming parity mismatch: mem=%+v stream=%+v", memRep, streamRep))
	}
	return SelfTestCaseResult{
		ID:            id,
		Category:      "megascale",
		Passed:        true,
		Expected:      expected,
		ActualVerdict: "FAIL",
		ZeroWrites:    true,
		Detail:        fmt.Sprintf("streaming slicer rejected over-budget (exprs=%d>2) and missing targets fail-closed, and matched reference SHA-256 (%s) across mutual back-edges", streamRep.SlicedExprs, streamRep.OutputSHA256[:16]),
	}
}

func runE15SpecConeQuarantineSelfTest() SelfTestCaseResult {
	id := "E15_speccone_epsilon_elab_nanoda_quarantine"
	expected := "SpecConeAudit v2 quarantines Classical.epsilon, elab/modifyEnv, and enable_nanoda:false while isolating _root_.RiemannHypothesis and discharging LLC"
	fail := func(msg string) SelfTestCaseResult {
		return SelfTestCaseResult{ID: id, Category: "megascale", Passed: false, Expected: expected, ActualVerdict: "FAIL", ZeroWrites: true, Detail: msg}
	}

	src := `import Mathlib
elab "new_file" m:(ppSpace ident)? : command => do
  modifyEnv (·.setMainModule m.getId)
namespace LocalCorrespondence
def IsLocalLanglandsData (a : Nat) : Prop := a = a
def LLC : Prop := (∃ a, IsLocalLanglandsData a)
end LocalCorrespondence
noncomputable def chooseGL (x : Nat) : Nat := Classical.epsilon fun y => y = x
namespace Results
theorem words : LocalCorrespondence.LLC := sorry
theorem ramanujan : (∀ a, LocalCorrespondence.IsLocalLanglandsData a → True) := sorry
theorem rh_bundle : (∀ a, UnwitnessedPred a → True) ∧ _root_.RiemannHypothesis := sorry
end Results
`
	comp := []byte(`{"theorem_names":["Results.words","Results.ramanujan"],"permitted_axioms":["propext","Classical.choice","Quot.sound"],"enable_nanoda":false}`)
	rep := AuditSpecConeText("e15_fixture", src, comp, "", 500)

	if rep.AdmittedToPureCore {
		return fail("expected BM-6 quarantine (admitted_to_pure_core=false)")
	}
	if rep.ClassicalEpsilonCount < 1 || rep.ElabCount < 1 || rep.ModifyEnvCount < 1 || !slices.Contains(rep.DisabledKernels, "nanoda") {
		return fail(fmt.Sprintf("missed trap signals: eps=%d elab=%d modEnv=%d disabled=%v", rep.ClassicalEpsilonCount, rep.ElabCount, rep.ModifyEnvCount, rep.DisabledKernels))
	}
	if len(rep.UnconditionalMathlibConjuncts) != 1 || rep.UnconditionalMathlibConjuncts[0].Conjunct != "_root_.RiemannHypothesis" {
		return fail(fmt.Sprintf("failed to isolate _root_.RiemannHypothesis: %+v", rep.UnconditionalMathlibConjuncts))
	}
	if len(rep.DischargedAntecedents) != 1 || rep.DischargedAntecedents[0].Predicate != "LocalCorrespondence.IsLocalLanglandsData" {
		return fail(fmt.Sprintf("failed to discharge LLC antecedent: %+v", rep.DischargedAntecedents))
	}
	return SelfTestCaseResult{
		ID:            id,
		Category:      "megascale",
		Passed:        true,
		Expected:      expected,
		ActualVerdict: "FAIL",
		ZeroWrites:    true,
		Detail:        "SpecConeAudit v2 quarantined Classical.epsilon + elab/modifyEnv + disabled nanoda while isolating _root_.RiemannHypothesis and discharging LLC",
	}
}

func runE16LakefileUncoveredRootsSelfTest() SelfTestCaseResult {
	id := "E16_speccone_lakefile_uncovered_roots"
	expected := "SpecConeAudit v2 catches 0% comparator/defaultTarget coverage (AbcConjecture, ZilberPink) and blocks pure-core admission"
	fail := func(msg string) SelfTestCaseResult {
		return SelfTestCaseResult{ID: id, Category: "megascale", Passed: false, Expected: expected, ActualVerdict: "FAIL", ZeroWrites: true, Detail: msg}
	}

	src := "theorem ok_thm (n : Nat) : n = n := rfl\n"
	comp := []byte(`{"theorem_names":["ok_thm"],"permitted_axioms":["propext"],"enable_nanoda":true}`)
	lake := `
defaultTargets = ["Top1"]
[[lean_lib]]
name = "Top1"
roots = ["Results"]

[[lean_lib]]
name = "s17_L0"
roots = ["AbcConjecture", "ZilberPink"]
`
	rep := AuditSpecConeText("e16_fixture", src, comp, lake, 500)
	if rep.AdmittedToPureCore {
		return fail("expected uncovered lakefile roots to block pure-core admission")
	}
	if !slices.Contains(rep.LakefileUncoveredRoots, "AbcConjecture") || !slices.Contains(rep.LakefileUncoveredRoots, "ZilberPink") {
		return fail(fmt.Sprintf("missed uncovered roots AbcConjecture/ZilberPink: got %v", rep.LakefileUncoveredRoots))
	}
	if !slices.Contains(rep.Flags, "LAKEFILE_UNCOVERED_ROOTS_PRESENT") {
		return fail(fmt.Sprintf("missing LAKEFILE_UNCOVERED_ROOTS_PRESENT flag: got %v", rep.Flags))
	}
	return SelfTestCaseResult{
		ID:            id,
		Category:      "megascale",
		Passed:        true,
		Expected:      expected,
		ActualVerdict: "FAIL",
		ZeroWrites:    true,
		Detail:        "SpecConeAudit v2 caught 0% covered lakefile roots [AbcConjecture, ZilberPink] and blocked pure-core seal",
	}
}

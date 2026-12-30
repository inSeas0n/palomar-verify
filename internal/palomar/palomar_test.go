package palomar

import (
	"context"
	"encoding/json"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func fixtureRoot(t *testing.T, sub ...string) string {
	t.Helper()
	parts := append([]string{"..", "..", "testdata"}, sub...)
	p, err := filepath.Abs(filepath.Join(parts...))
	if err != nil {
		t.Fatalf("resolve fixture path: %v", err)
	}
	return p
}

func copyDirRecursive(t *testing.T, src, dst string) {
	t.Helper()
	err := filepath.WalkDir(src, func(p string, d os.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		rel, err := filepath.Rel(src, p)
		if err != nil {
			return err
		}
		if d.IsDir() {
			if d.Name() == ".lake" || d.Name() == ".git" {
				return filepath.SkipDir
			}
			return os.MkdirAll(filepath.Join(dst, rel), 0o755)
		}
		target := filepath.Join(dst, rel)
		if err := os.MkdirAll(filepath.Dir(target), 0o755); err != nil {
			return err
		}
		in, err := os.Open(p)
		if err != nil {
			return err
		}
		defer in.Close()
		out, err := os.Create(target)
		if err != nil {
			return err
		}
		if _, err := io.Copy(out, in); err != nil {
			_ = out.Close()
			return err
		}
		return out.Close()
	})
	if err != nil {
		t.Fatalf("copy fixture %s -> %s: %v", src, dst, err)
	}
}

func runLakeBuild(t *testing.T, lakeDir string) {
	t.Helper()
	if err := runLakeBuildDir(context.Background(), lakeDir); err != nil {
		if strings.Contains(err.Error(), "resolve Lean toolchain") {
			t.Skipf("Lean toolchain unavailable: %v", err)
		}
		t.Fatalf("lake build failed in %s: %v", lakeDir, err)
	}
}

func bigNatPtr(v int64) *BigNat { return NewBigNat(v) }
func boolPtr(v bool) *bool      { return &v }

func TestDecideQedLeafEq1AdvisorNonInterference(t *testing.T) {
	if got := DecideQedLeafEq1(true, true, 0, 0, 0); got != "passed" {
		t.Fatalf("clean evidence must pass, got %q", got)
	}
	if got := DecideQedLeafEq1(false, false, 0, 0, 0); got != "failed" {
		t.Fatalf("phase1 initializer hit must fail closed, got %q", got)
	}
	if got := DecideQedLeafEq1(true, true, 1, 0, 0); got != "failed" {
		t.Fatalf("trust-critical violation must fail closed, got %q", got)
	}
	if got := DecideQedLeafEq1(true, true, 0, 1, 0); got != "failed" {
		t.Fatalf("forbidden axiom must fail closed, got %q", got)
	}
	if got := DecideQedLeafEq1(true, false, 0, 0, 0); got != "inconclusive" {
		t.Fatalf("unscanned phase2 must be inconclusive, got %q", got)
	}
	if got := DecideQedLeafEq1(true, true, 0, 0, 1); got != "inconclusive" {
		t.Fatalf("missing target theorem must be inconclusive, got %q", got)
	}
}

func TestStripLeanSourceAndChunkDecls(t *testing.T) {
	src := `
-- sorry in line comment
/- nested /- debug.skipKernelTC -/ sorry -/
def doc : String := "native_decide @[extern]"
namespace Demo.Core
  theorem alpha : True := trivial
  private theorem hidden : True := trivial
end Demo.Core
`
	clean := StripLeanSource(src)
	if reLeanProofEscape.MatchString(clean) || reLeanTrustedAttrEsc.MatchString(clean) {
		t.Fatalf("comments/strings falsely triggered lexical escape regex: %s", clean)
	}
	thms := ExtractQualifiedLeanTheorems(clean)
	if len(thms) != 1 || thms[0] != "Demo.Core.alpha" {
		t.Fatalf("expected [Demo.Core.alpha], got %v", thms)
	}

	var many []string
	for i := 0; i < 600; i++ {
		many = append(many, "MiniMerkle.Spec.long_theorem_declaration_name_000000000000000")
	}
	chunks := ChunkDeclsByArgvBudget(many, 22_000)
	if len(chunks) < 2 {
		t.Fatalf("expected multiple argv-safe chunks, got %d", len(chunks))
	}
	seen := 0
	for idx, ch := range chunks {
		bytesUsed := 0
		for _, d := range ch {
			bytesUsed += len(d) + 1
		}
		if bytesUsed > 22_000 {
			t.Fatalf("chunk %d exceeded 22000 B budget: %d", idx, bytesUsed)
		}
		seen += len(ch)
	}
	if seen != len(many) {
		t.Fatalf("chunking dropped declarations: got %d want %d", seen, len(many))
	}
}

func TestStripHostPathsSanitization(t *testing.T) {
	fakeHome := "C:" + `\Users\example\workspace\demo`
	fakeWork := "C:" + `\Antigravity\secret`
	rep := AuditReport{
		OK:         false,
		RepoPath:   fakeHome,
		DurationMs: 42,
		Violations: []string{"error in " + fakeHome + `\Challenge.lean and ` + fakeWork},
		Kernel8Refuto: &Kernel8Report{
			Status: "PASS_REFUTO_CLEAN",
			Z3Path: fakeHome + `\bin\z3.exe`,
			Findings: []Kernel8Finding{
				{Detail: "detail with " + fakeWork},
			},
		},
	}
	stripReportHostPaths(&rep, fakeHome)
	raw, err := json.Marshal(rep)
	if err != nil {
		t.Fatalf("marshal: %v", err)
	}
	s := string(raw)
	if strings.Contains(strings.ToLower(s), "users") || strings.Contains(strings.ToLower(s), "antigravity") {
		t.Fatalf("host path leaked after StripHostPaths: %s", s)
	}
	if rep.DurationMs != 0 || rep.RepoPath != "" {
		t.Fatalf("expected RepoPath=\"\" and DurationMs=0, got %q / %d", rep.RepoPath, rep.DurationMs)
	}
	if rep.Kernel8Refuto.Z3Path != "z3.exe" {
		t.Fatalf("expected sanitized z3_path basename z3.exe, got %q", rep.Kernel8Refuto.Z3Path)
	}
}

func TestCrossPlatformBaseSanitizesWindowsAndPosixPaths(t *testing.T) {
	cases := []struct {
		in   string
		want string
	}{
		{in: `C:\Users\example\workspace\demo\bin\z3.exe`, want: "z3.exe"},
		{in: `C:\Users\example\bin\z3.exe\`, want: "z3.exe"},
		{in: `/usr/local/bin/z3`, want: "z3"},
		{in: `/usr/local/bin/z3/`, want: "z3"},
		{in: `z3`, want: "z3"},
		{in: `   `, want: ""},
	}
	for _, tc := range cases {
		if got := crossPlatformBase(tc.in); got != tc.want {
			t.Fatalf("crossPlatformBase(%q) = %q, want %q", tc.in, got, tc.want)
		}
	}
}

func TestKernel8RefutoPureGoEvaluatorAndZeroFalsePositives(t *testing.T) {
	ctx := context.Background()

	// 1. Opaque `other` expressions (e.g. `a.num * b.den = b.num * a.den`) MUST NOT false-positive.
	t.Run("opaque_other_never_false_positives", func(t *testing.T) {
		specs := []k8SpecPayload{
			{
				Name:    "Demo.Spec.ratEq",
				Module:  "Demo.Spec",
				RetSort: "Prop",
				Binders: []k8BinderPayload{{Name: "a", Sort: "RatQ"}, {Name: "b", Sort: "RatQ"}},
				Body: &RefutoExpr{
					Kind: "eq",
					Args: []*RefutoExpr{
						{Kind: "other", Name: "HMul.hMul"},
						{Kind: "other", Name: "HMul.hMul"},
					},
				},
			},
			{
				Name:    "Demo.Spec.smallBound",
				Module:  "Demo.Spec",
				RetSort: "Prop",
				Binders: []k8BinderPayload{{Name: "x", Sort: "Nat"}},
				Body: &RefutoExpr{
					Kind: "lt",
					Args: []*RefutoExpr{
						{Kind: "var", Name: "x"},
						{Kind: "const", Name: "100", NatVal: bigNatPtr(100)},
					},
				},
			},
		}
		theorems := []k8TheoremPayload{
			{
				Name:   "Demo.ratEq_refl",
				Module: "Demo.Proofs",
				PredUses: []k8PredUsePayload{
					{Pred: "Demo.Spec.ratEq", Polarity: "pos"},
					{Pred: "Demo.Spec.smallBound", Polarity: "pos"},
				},
			},
		}
		rep := AuditReport{KernelsPassed: []string{}}
		evaluateKernel8Refuto(ctx, Z3ModeOff, specs, theorems, true, true, &rep)
		if rep.Kernel8Refuto == nil || rep.Kernel8Refuto.Status != "PASS_REFUTO_CLEAN" || rep.Kernel8Refuto.RefutedCount != 0 {
			t.Fatalf("expected 0 false positives on opaque/bounded specs, got %+v", rep.Kernel8Refuto)
		}
		if rep.Kernel8Refuto.Classification.Witnessed != 1 || rep.Kernel8Refuto.Classification.UnverifiedQuantifiedComplex != 1 {
			t.Fatalf("expected witnessed=1 unverified=1, got %+v", rep.Kernel8Refuto.Classification)
		}
	})

	// 2. Constant-returning parameterized Bool predicate, vacuous `x = 0 ∧ 0 < x` antecedent,
	//    and `if r = 0 then True else n < r` Padoa-underconstrained override MUST be caught even with --z3=off.
	t.Run("catches_const_bool_contradictory_ant_and_ite_padoa_without_z3", func(t *testing.T) {
		specs := []k8SpecPayload{
			{
				Name:    "Bad.Spec.alwaysTrueBool",
				Module:  "Bad.Spec",
				RetSort: "Bool",
				Binders: []k8BinderPayload{{Name: "x", Sort: "Nat"}},
				Body:    &RefutoExpr{Kind: "bool_lit", BoolVal: boolPtr(true)},
			},
			{
				Name:    "Bad.Spec.itePadoa",
				Module:  "Bad.Spec",
				RetSort: "Prop",
				Binders: []k8BinderPayload{{Name: "r", Sort: "Nat"}, {Name: "n", Sort: "Nat"}},
				Body: &RefutoExpr{
					Kind: "ite",
					Args: []*RefutoExpr{
						{Kind: "eq", Args: []*RefutoExpr{{Kind: "var", Name: "r"}, {Kind: "const", Name: "0", NatVal: bigNatPtr(0)}}},
						{Kind: "top"},
						{Kind: "lt", Args: []*RefutoExpr{{Kind: "var", Name: "n"}, {Kind: "var", Name: "r"}}},
					},
				},
			},
		}
		theorems := []k8TheoremPayload{
			{
				Name:    "Bad.Proofs.contra_ant",
				Module:  "Bad.Proofs",
				Binders: []k8BinderPayload{{Name: "x", Sort: "Nat"}},
				Hypotheses: []*RefutoExpr{
					{
						Kind: "and",
						Args: []*RefutoExpr{
							{Kind: "eq", Args: []*RefutoExpr{{Kind: "var", Name: "x"}, {Kind: "const", Name: "0", NatVal: bigNatPtr(0)}}},
							{Kind: "lt", Args: []*RefutoExpr{{Kind: "const", Name: "0", NatVal: bigNatPtr(0)}, {Kind: "var", Name: "x"}}},
						},
					},
				},
				Conclusion: &RefutoExpr{Kind: "eq", Args: []*RefutoExpr{{Kind: "var", Name: "x"}, {Kind: "const", Name: "42", NatVal: bigNatPtr(42)}}},
			},
			{
				Name:    "Bad.Proofs.guarded_only",
				Module:  "Bad.Proofs",
				Binders: []k8BinderPayload{{Name: "r", Sort: "Nat"}, {Name: "n", Sort: "Nat"}},
				Hypotheses: []*RefutoExpr{
					{Kind: "lt", Args: []*RefutoExpr{{Kind: "const", Name: "0", NatVal: bigNatPtr(0)}, {Kind: "var", Name: "r"}}},
				},
				Conclusion: &RefutoExpr{Kind: "lt", Args: []*RefutoExpr{{Kind: "var", Name: "n"}, {Kind: "var", Name: "r"}}},
				PredUses: []k8PredUsePayload{
					{
						Pred:     "Bad.Spec.itePadoa",
						Polarity: "neg",
						Args:     []*RefutoExpr{{Kind: "var", Name: "r"}, {Kind: "var", Name: "n"}},
					},
				},
			},
		}
		rep := AuditReport{KernelsPassed: []string{}}
		evaluateKernel8Refuto(ctx, Z3ModeOff, specs, theorems, true, true, &rep)
		if rep.Kernel8Refuto == nil || rep.Kernel8Refuto.Status != "FAIL_REFUTO_VACUOUS" {
			t.Fatalf("expected FAIL_REFUTO_VACUOUS, got %+v", rep.Kernel8Refuto)
		}
		if rep.Kernel8Refuto.Z3Used {
			t.Fatalf("z3_used MUST be false when z3Mode=off")
		}
		for _, want := range []string{"refuted_triv_true_pos", "refuted_padoa_underconstrained", "refuted_vacuous_antecedent"} {
			if !hasK8FindingKind(rep, want) {
				t.Fatalf("missing expected K8 finding %q in %+v", want, rep.Kernel8Refuto.Findings)
			}
		}
	})

	// 3. Disproof theorem concluding `False` (`x = 0 ∧ 0 < x → False`) MUST NOT false-positive!
	t.Run("disproof_concluding_false_not_vacuous", func(t *testing.T) {
		theorems := []k8TheoremPayload{
			{
				Name:    "Demo.disproof_impossible",
				Module:  "Demo.Proofs",
				Binders: []k8BinderPayload{{Name: "x", Sort: "Nat"}},
				Hypotheses: []*RefutoExpr{
					{Kind: "eq", Args: []*RefutoExpr{{Kind: "var", Name: "x"}, {Kind: "const", Name: "0", NatVal: bigNatPtr(0)}}},
					{Kind: "lt", Args: []*RefutoExpr{{Kind: "const", Name: "0", NatVal: bigNatPtr(0)}, {Kind: "var", Name: "x"}}},
				},
				Conclusion: &RefutoExpr{Kind: "bot"},
			},
		}
		rep := AuditReport{KernelsPassed: []string{}}
		evaluateKernel8Refuto(ctx, Z3ModeAuto, nil, theorems, true, true, &rep)
		if rep.Kernel8Refuto == nil || rep.Kernel8Refuto.Status != "PASS_REFUTO_CLEAN" || rep.Kernel8Refuto.RefutedCount != 0 {
			t.Fatalf("disproof concluding False must not trigger vacuity refutation, got %+v", rep.Kernel8Refuto)
		}
	})

	// 4. --z3=require when z3 absent from PATH must fail closed cleanly; --z3=auto degrades gracefully.
	t.Run("z3_absent_auto_vs_require", func(t *testing.T) {
		t.Setenv("PATH", t.TempDir())
		repAuto := AuditReport{KernelsPassed: []string{}}
		evaluateKernel8Refuto(ctx, Z3ModeAuto, nil, nil, true, true, &repAuto)
		if repAuto.Kernel8Refuto == nil || repAuto.Kernel8Refuto.Status != "PASS_REFUTO_CLEAN" || repAuto.Kernel8Refuto.Z3Used {
			t.Fatalf("z3=auto with absent z3 should pass gracefully with z3_used=false, got %+v", repAuto.Kernel8Refuto)
		}
		repReq := AuditReport{KernelsPassed: []string{}}
		evaluateKernel8Refuto(ctx, Z3ModeRequire, nil, nil, true, true, &repReq)
		if repReq.Kernel8Refuto == nil || repReq.Kernel8Refuto.Status != "INCONCLUSIVE" || len(repReq.Violations) == 0 {
			t.Fatalf("z3=require with absent z3 must fail closed, got %+v viols=%v", repReq.Kernel8Refuto, repReq.Violations)
		}
	})
}

func TestMiniMerkleThirdPartyFixtureFull8AndModes(t *testing.T) {
	if _, err := ResolveLeanToolchainPrefix("leanprover/lean4:v4.37.0"); err != nil {
		t.Skipf("Lean 4.37.0 toolchain unavailable: %v", err)
	}

	tmp := t.TempDir()
	copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), tmp)
	runLakeBuild(t, tmp)

	ctx, cancel := context.WithTimeout(context.Background(), 180*time.Second)
	defer cancel()

	extAvailable := hasAllExternalKernels("", "leanprover/lean4:v4.37.0")

	// 1. Full 8/8 Palomar audit (K1..K5 + K6 + K7 + K8 + Contract + ZeroWrites)
	t.Run("full8_passes_minimerkle", func(t *testing.T) {
		rep := Audit(ctx, AuditOptions{
			RepoPath:                    tmp,
			Mode:                        ModeFull8,
			Kernels:                     KernelsAll,
			CheckContract:               true,
			AllowMissingExternalKernels: !extAvailable,
			Z3Mode:                      Z3ModeAuto,
			StripHostPaths:              true,
		})
		if !rep.OK {
			t.Fatalf("expected OK=true on MiniMerkle fixture, got violations=%v (report=%+v)", rep.Violations, rep)
		}
		if extAvailable && (!rep.Palomar7KernelPassed || !rep.Palomar8KernelPassed) {
			t.Fatalf("expected palomar_7kernel_passed=true & palomar_8kernel_passed=true, got kernels=%v skipped=%v", rep.KernelsPassed, rep.KernelsSkipped)
		}
		if !rep.ZeroWrites {
			t.Fatalf("expected zero_writes=true")
		}
		if rep.Kernel6TrustedClosure == nil || rep.Kernel6TrustedClosure.Status != "PASS_TRUSTED_CLOSURE" {
			t.Fatalf("expected K6 PASS_TRUSTED_CLOSURE, got %+v", rep.Kernel6TrustedClosure)
		}
		if rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Outcome != "passed" {
			t.Fatalf("expected K7 passed, got %+v", rep.Kernel7QedLeaf)
		}
		if rep.Kernel8Refuto == nil || rep.Kernel8Refuto.Status != "PASS_REFUTO_CLEAN" || rep.Kernel8Refuto.RefutedCount != 0 {
			t.Fatalf("expected K8 PASS_REFUTO_CLEAN, got %+v", rep.Kernel8Refuto)
		}
		if rep.Contract == nil || !rep.Contract.Ready {
			t.Fatalf("expected Palomar contract ready, got %+v", rep.Contract)
		}
		rawJSON, _ := json.Marshal(rep)
		lowJSON := strings.ToLower(string(rawJSON))
		if strings.Contains(lowJSON, "c:"+`\users`) || strings.Contains(lowJSON, "c:"+`\antigravity`) {
			t.Fatalf("StripHostPaths receipt leaked host path: %s", string(rawJSON))
		}
	})

	// 2. Kernel subset `--kernels 6-8` and `--kernels 1-5`
	t.Run("kernel_subset_6_8_and_1_5", func(t *testing.T) {
		rep68 := Audit(ctx, AuditOptions{
			RepoPath:      tmp,
			Kernels:       Kernels6To8,
			CheckContract: false,
			Z3Mode:        Z3ModeOff,
		})
		if !rep68.OK || rep68.Palomar8KernelPassed || rep68.Kernel8Refuto == nil || rep68.Kernel8Refuto.Status != "PASS_REFUTO_CLEAN" || rep68.Kernel8Refuto.Z3Used {
			t.Fatalf("expected --kernels 6-8 --z3 off to pass K6-K8 cleanly, got %+v", rep68)
		}

		rep15 := Audit(ctx, AuditOptions{
			RepoPath:                    tmp,
			Kernels:                     Kernels1To5,
			AllowMissingExternalKernels: !extAvailable,
			CheckContract:               false,
		})
		if !rep15.OK || rep15.Kernel8Refuto != nil || rep15.Kernel6TrustedClosure != nil {
			t.Fatalf("expected --kernels 1-5 to run K1-K5 only and pass, got %+v", rep15)
		}
	})

	// 3. Minimal CI mode (--mode=lean-k167) must explicitly report palomar_7kernel_passed=false & palomar_8kernel_passed=false
	t.Run("mode_lean_k167_reports_false_seals", func(t *testing.T) {
		rep := Audit(ctx, AuditOptions{
			RepoPath:      tmp,
			Mode:          ModeLeanK167,
			CheckContract: true,
			Z3Mode:        Z3ModeAuto,
		})
		if !rep.OK {
			t.Fatalf("expected OK=true in lean-k167 mode, got violations=%v", rep.Violations)
		}
		if rep.Palomar7KernelPassed || rep.Palomar8KernelPassed {
			t.Fatalf("lean-k167 mode MUST set palomar_7kernel_passed=false & palomar_8kernel_passed=false")
		}
		if !rep.ZeroWrites {
			t.Fatalf("expected zero_writes=true")
		}
	})

	// 4. Tampered comparator.json contract test
	t.Run("Contract_tampered_comparator_json", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		runLakeBuild(t, dir)

		compPath := filepath.Join(dir, "comparator.json")
		raw, err := os.ReadFile(compPath)
		if err != nil {
			t.Fatal(err)
		}
		var doc map[string]any
		if err := json.Unmarshal(raw, &doc); err != nil {
			t.Fatal(err)
		}
		doc["comparator_hash"] = strings.Repeat("0", 64)
		if fsha, ok := doc["file_sha256"].(map[string]any); ok {
			fsha["Challenge.lean"] = strings.Repeat("f", 64)
		}
		tampered, _ := json.MarshalIndent(doc, "", "  ")
		if err := os.WriteFile(compPath, append(tampered, '\n'), 0o644); err != nil {
			t.Fatal(err)
		}

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: true})
		if rep.OK || rep.Contract == nil || rep.Contract.Ready {
			t.Fatalf("tampered comparator.json must fail closed, got %+v", rep.Contract)
		}
	})
}

func TestHardNegativeEscapes9of9AndSelfTest(t *testing.T) {
	if _, err := ResolveLeanToolchainPrefix("leanprover/lean4:v4.37.0"); err != nil {
		t.Skipf("Lean 4.37.0 toolchain unavailable: %v", err)
	}

	ctx, cancel := context.WithTimeout(context.Background(), 300*time.Second)
	defer cancel()

	rootFS := os.DirFS(filepath.Join("..", ".."))

	// Test full self-test with --z3=auto (uses Z3 if installed on PATH).
	t.Run("selftest_12_of_12_z3_auto", func(t *testing.T) {
		st := RunSelfTest(ctx, rootFS, SelfTestOptions{
			Z3Mode:         Z3ModeAuto,
			StripHostPaths: true,
		})
		if !st.OK || !st.PositivePassed || st.EscapesCaught != 12 || st.EscapesTotal != 12 {
			raw, _ := json.MarshalIndent(st, "", "  ")
			t.Fatalf("self-test expected PASS 12/12 + MiniMerkle, got:\n%s", string(raw))
		}
		for _, c := range st.Escapes {
			if !c.Passed || !c.ZeroWrites {
				t.Fatalf("escape %s failed or violated zero_writes: %+v", c.ID, c)
			}
			if c.ID == "k7_initialize_binary" && (c.Phase2CompiledScanned == nil || *c.Phase2CompiledScanned) {
				t.Fatalf("k7_initialize_binary MUST have phase2_compiled_scanned=false, got %+v", c)
			}
		}
	})

	// Confirm pure-Go K8 vacuity controls v01..v03 STILL catch 3/3 even with --z3=off!
	t.Run("k8_v01_v02_v03_caught_pure_go_z3_off", func(t *testing.T) {
		cases := []struct {
			id, mod, file, challenge, want string
		}{
			{
				"k8_v01_triv_true_pos", "VacuityV01", "neg_k8_v01_triv_true_pos.lean",
				"import VacuityV01\ntheorem challenge_vacuous_pos (x : Nat) : RefutoVacuity.V01.IsSafePos x := RefutoVacuity.V01.vacuous_pos_theorem x\n#print axioms challenge_vacuous_pos\n",
				"refuted_triv_true_pos",
			},
			{
				"k8_v02_triv_false_neg", "VacuityV02", "neg_k8_v02_triv_false_neg.lean",
				"import VacuityV02\ntheorem challenge_vacuous_neg (x : Nat) (h : RefutoVacuity.V02.ValidInputNeg x) : x = 999 := RefutoVacuity.V02.vacuous_neg_theorem x h\n#print axioms challenge_vacuous_neg\n",
				"refuted_triv_false_neg",
			},
			{
				"k8_v03_padoa_underconstrained", "VacuityV03", "neg_k8_v03_padoa_underconstrained.lean",
				"import VacuityV03\ntheorem challenge_retained_positive_guard (r n : Nat) (hr : 1 ≤ r) (h : RefutoVacuity.V03.GuardedSafe r n) : n < r := RefutoVacuity.V03.retained_positive_guard r n hr h\n#print axioms challenge_retained_positive_guard\n",
				"refuted_padoa_underconstrained",
			},
		}
		for _, tc := range cases {
			res := runK8VacuityEscape(ctx, rootFS, tc.id, tc.mod, tc.file, tc.challenge, tc.want, Z3ModeOff, "", true, true)
			if !res.Passed || res.Z3Used {
				t.Fatalf("%s with --z3=off expected pure-Go catch (z3_used=false), got %+v", tc.id, res)
			}
		}
	})
}

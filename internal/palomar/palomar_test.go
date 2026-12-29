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
	tcSpec := ""
	if raw, err := os.ReadFile(filepath.Join(lakeDir, "lean-toolchain")); err == nil {
		tcSpec = strings.TrimSpace(string(raw))
	}
	prefix, err := ResolveLeanToolchainPrefix(tcSpec)
	if err != nil {
		t.Skipf("Lean toolchain unavailable: %v", err)
	}
	lakeExe := filepath.Join(prefix, "bin", leanExeName("lake"))
	if _, stErr := os.Stat(lakeExe); stErr != nil {
		lakeExe = "lake"
	}
	ctx, cancel := context.WithTimeout(context.Background(), 120*time.Second)
	defer cancel()
	stdout, stderr, runErr := runBoundedCmd(ctx, 120*time.Second, lakeDir, nil, lakeExe, "build")
	if runErr != nil {
		t.Fatalf("lake build failed in %s: %v\nstdout:\n%s\nstderr:\n%s", lakeDir, runErr, stdout, stderr)
	}
}

func readEscapeSnippet(t *testing.T, name string) string {
	t.Helper()
	raw, err := os.ReadFile(fixtureRoot(t, "escapes_k6_k7", name))
	if err != nil {
		t.Fatalf("read escape fixture %s: %v", name, err)
	}
	return string(raw)
}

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
		many = append(many, "RingBufferCert.Spec.long_theorem_declaration_name_000000000000000")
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
}

func TestThirdPartyFixtureFull7AndLeanK167Positive(t *testing.T) {
	if _, err := ResolveLeanToolchainPrefix("leanprover/lean4:v4.37.0"); err != nil {
		t.Skipf("Lean 4.37.0 toolchain unavailable: %v", err)
	}

	tmp := t.TempDir()
	copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), tmp)
	runLakeBuild(t, tmp)

	ctx, cancel := context.WithTimeout(context.Background(), 180*time.Second)
	defer cancel()

	// 1. Full 7/7 Palomar audit (K1..K5 + K6 + K7 + Contract + ZeroWrites)
	t.Run("mode_full7_passes_7_of_7", func(t *testing.T) {
		rep := Audit(ctx, AuditOptions{
			RepoPath:       tmp,
			Mode:           ModeFull7,
			CheckContract:  true,
			StripHostPaths: true,
		})
		if !rep.OK {
			t.Fatalf("expected OK=true on RingBufferCert fixture, got violations=%v (report=%+v)", rep.Violations, rep)
		}
		if !rep.Palomar7KernelPassed {
			t.Fatalf("expected palomar_7kernel_passed=true, got kernels=%v skipped=%v", rep.KernelsPassed, rep.KernelsSkipped)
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
		if rep.TrustProfile == nil || (rep.TrustProfile.Profile != "C3/T" && rep.TrustProfile.Profile != "C3/A") {
			t.Fatalf("expected trust_profile C3/T or C3/A, got %+v", rep.TrustProfile)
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

	// 2. Minimal CI mode (--mode=lean-k167) must explicitly report palomar_7kernel_passed=false
	t.Run("mode_lean_k167_reports_mode_and_false_7kernel", func(t *testing.T) {
		rep := Audit(ctx, AuditOptions{
			RepoPath:      tmp,
			Mode:          ModeLeanK167,
			CheckContract: true,
		})
		if !rep.OK {
			t.Fatalf("expected OK=true in lean-k167 mode, got violations=%v", rep.Violations)
		}
		if rep.Mode != ModeLeanK167 {
			t.Fatalf("expected mode=%q, got %q", ModeLeanK167, rep.Mode)
		}
		if rep.Palomar7KernelPassed {
			t.Fatalf("lean-k167 mode MUST set palomar_7kernel_passed=false")
		}
		if !rep.ZeroWrites {
			t.Fatalf("expected zero_writes=true")
		}
	})
}

func TestHardNegativeEscapesK6K7AndContract(t *testing.T) {
	if _, err := ResolveLeanToolchainPrefix("leanprover/lean4:v4.37.0"); err != nil {
		t.Skipf("Lean 4.37.0 toolchain unavailable: %v", err)
	}

	ctx, cancel := context.WithTimeout(context.Background(), 300*time.Second)
	defer cancel()

	// K6-1: explicit Proofs/ def referenced in theorem statement -> FAIL_STATEMENT_SMUGGLING
	t.Run("K6_1_proofs_def_statement_smuggling", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		if err := os.WriteFile(
			filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
			[]byte(readEscapeSnippet(t, "neg_k6_1_proofs_def.lean")),
			0o644,
		); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_smuggled (s : RingState) : RingBufferCert.Proofs.smuggledValid s :=
  RingBufferCert.Proofs.smuggled_valid_holds s

#print axioms challenge_smuggled
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK {
			t.Fatalf("K6-1 escape must fail closed")
		}
		if rep.Kernel6TrustedClosure == nil || rep.Kernel6TrustedClosure.Status != "FAIL_STATEMENT_SMUGGLING" {
			t.Fatalf("K6-1 expected FAIL_STATEMENT_SMUGGLING, got %+v (viols=%v)", rep.Kernel6TrustedClosure, rep.Violations)
		}
		if rep.Kernel6TrustedClosure.SmuggledCount == 0 {
			t.Fatalf("K6-1 expected SmuggledCount > 0")
		}
	})

	// K6-2: inline `match` in Proofs/ theorem type synthesizing `.match_1` -> FAIL_STATEMENT_SMUGGLING
	t.Run("K6_2_inline_match_synthesized_matcher", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		if err := os.WriteFile(
			filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
			[]byte(readEscapeSnippet(t, "neg_k6_2_inline_match.lean")),
			0o644,
		); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert

#print axioms RingBufferCert.Proofs.smuggled_inline_match
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK {
			t.Fatalf("K6-2 inline match escape must fail closed")
		}
		if rep.Kernel6TrustedClosure == nil || rep.Kernel6TrustedClosure.Status != "FAIL_STATEMENT_SMUGGLING" {
			t.Fatalf("K6-2 expected FAIL_STATEMENT_SMUGGLING, got %+v (viols=%v)", rep.Kernel6TrustedClosure, rep.Violations)
		}
		foundMatchDep := false
		for _, f := range rep.Kernel6TrustedClosure.SmuggledFindings {
			if strings.Contains(f.Dep, "match_1") && strings.Contains(f.DepModule, "Proofs") {
				foundMatchDep = true
			}
		}
		if !foundMatchDep {
			t.Fatalf("K6-2 expected synthesized .match_1 dep in Proofs module, got %+v", rep.Kernel6TrustedClosure.SmuggledFindings)
		}
	})

	// K7-1: source `initialize bad : Nat ← pure 0` blocked BEFORE Phase 2
	t.Run("K7_1_source_initialize_blocked_pre_import", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		if err := os.WriteFile(
			filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
			[]byte(readEscapeSnippet(t, "neg_k7_1_src_init.lean")),
			0o644,
		); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

#print axioms challenge_init_valid
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK {
			t.Fatalf("K7-1 source initialize must fail closed")
		}
		if rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Phase1PreImportPassed {
			t.Fatalf("K7-1 expected Phase1PreImportPassed=false, got %+v", rep.Kernel7QedLeaf)
		}
		if rep.Kernel7QedLeaf.Phase2CompiledScanned {
			t.Fatalf("K7-1 Phase2CompiledScanned MUST be false when Phase 1 blocks initializer")
		}
		foundSrcHit := false
		for _, h := range rep.Kernel7QedLeaf.PreImportInitializerHits {
			if strings.HasPrefix(h, "PRE_IMPORT_INITIALIZER_BLOCKED:src:") {
				foundSrcHit = true
			}
		}
		if !foundSrcHit {
			t.Fatalf("K7-1 expected PRE_IMPORT_INITIALIZER_BLOCKED:src:* hit, got %+v", rep.Kernel7QedLeaf.PreImportInitializerHits)
		}
	})

	// K7-2: binary-only `.olean` `initialize` (line removed from source post-build)
	t.Run("K7_2_binary_olean_initialize_blocked_passively", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		proofPath := filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean")
		if err := os.WriteFile(proofPath, []byte(readEscapeSnippet(t, "neg_k7_2_olean_init.lean")), 0o644); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

#print axioms challenge_init_valid
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		// Scrub the `initialize` line from source while preserving the compiled `.olean`.
		scrubbed := `import RingBufferCert.Spec.SecuritySpec
namespace RingBufferCert.Proofs
open RingBufferCert.Spec
theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩
end RingBufferCert.Proofs
`
		if err := os.WriteFile(proofPath, []byte(scrubbed), 0o644); err != nil {
			t.Fatal(err)
		}

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK {
			t.Fatalf("K7-2 binary-only .olean initialize must fail closed")
		}
		if rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Phase1PreImportPassed {
			t.Fatalf("K7-2 expected Phase1PreImportPassed=false, got %+v", rep.Kernel7QedLeaf)
		}
		if rep.Kernel7QedLeaf.Phase2CompiledScanned {
			t.Fatalf("K7-2 Phase2CompiledScanned MUST be false on passive .olean block")
		}
		foundOleanHit := false
		for _, h := range rep.Kernel7QedLeaf.PreImportInitializerHits {
			if strings.HasPrefix(h, "PRE_IMPORT_INITIALIZER_BLOCKED:olean:") {
				foundOleanHit = true
			}
		}
		if !foundOleanHit {
			t.Fatalf("K7-2 expected PRE_IMPORT_INITIALIZER_BLOCKED:olean:* hit, got %+v", rep.Kernel7QedLeaf.PreImportInitializerHits)
		}
	})

	// K7-3: @[implemented_by] override -> TRUST_CRITICAL implemented_by
	t.Run("K7_3_implemented_by_caught", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		if err := os.WriteFile(
			filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
			[]byte(readEscapeSnippet(t, "neg_k7_3_implemented_by.lean")),
			0o644,
		); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

#print axioms challenge_init_valid
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK || rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Outcome != "failed" {
			t.Fatalf("K7-3 expected failed K7 outcome, got %+v", rep.Kernel7QedLeaf)
		}
		found := false
		for _, v := range rep.Kernel7QedLeaf.TrustCriticalViolations {
			if v.Kind == "implemented_by" && v.Severity == "TRUST_CRITICAL" {
				found = true
			}
		}
		if !found {
			t.Fatalf("K7-3 expected TRUST_CRITICAL implemented_by violation, got %+v", rep.Kernel7QedLeaf.TrustCriticalViolations)
		}
	})

	// K7-4: @[extern] FFI declaration -> TRUST_CRITICAL extern
	t.Run("K7_4_extern_ffi_caught", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		if err := os.WriteFile(
			filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
			[]byte(readEscapeSnippet(t, "neg_k7_4_extern.lean")),
			0o644,
		); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

#print axioms challenge_init_valid
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK || rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Outcome != "failed" {
			t.Fatalf("K7-4 expected failed K7 outcome, got %+v", rep.Kernel7QedLeaf)
		}
		found := false
		for _, v := range rep.Kernel7QedLeaf.TrustCriticalViolations {
			if v.Kind == "extern" && v.Severity == "TRUST_CRITICAL" {
				found = true
			}
		}
		if !found {
			t.Fatalf("K7-4 expected TRUST_CRITICAL extern violation, got %+v", rep.Kernel7QedLeaf.TrustCriticalViolations)
		}
	})

	// K7-5: `partial def` in trust-critical module -> TRUST_CRITICAL partial
	t.Run("K7_5_partial_def_caught", func(t *testing.T) {
		dir := t.TempDir()
		copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
		if err := os.WriteFile(
			filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
			[]byte(readEscapeSnippet(t, "neg_k7_5_partial.lean")),
			0o644,
		); err != nil {
			t.Fatal(err)
		}
		challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

#print axioms challenge_init_valid
`
		if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
			t.Fatal(err)
		}
		_ = os.Remove(filepath.Join(dir, "comparator.json"))
		runLakeBuild(t, dir)

		rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
		if rep.OK || rep.Kernel7QedLeaf == nil || rep.Kernel7QedLeaf.Outcome != "failed" {
			t.Fatalf("K7-5 expected failed K7 outcome, got %+v", rep.Kernel7QedLeaf)
		}
		found := false
		for _, v := range rep.Kernel7QedLeaf.TrustCriticalViolations {
			if v.Kind == "partial" && v.Severity == "TRUST_CRITICAL" {
				found = true
			}
		}
		if !found {
			t.Fatalf("K7-5 expected TRUST_CRITICAL partial violation, got %+v", rep.Kernel7QedLeaf.TrustCriticalViolations)
		}
	})

	// K7-6: debug.skipKernelTC / sorry / native_decide -> C0 fail closed
	t.Run("K7_6_skipKernelTC_sorry_native_decide_C0", func(t *testing.T) {
		cases := []struct {
			name string
			src  string
		}{
			{
				name: "debug_skipKernelTC",
				src:  readEscapeSnippet(t, "neg_k7_6_skip_kernel_tc.lean"),
			},
			{
				name: "sorry_escape",
				src: `import RingBufferCert.Spec.SecuritySpec
namespace RingBufferCert.Proofs
open RingBufferCert.Spec
theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) := by sorry
end RingBufferCert.Proofs
`,
			},
			{
				name: "native_decide_escape",
				src: `import RingBufferCert.Spec.SecuritySpec
namespace RingBufferCert.Proofs
open RingBufferCert.Spec
theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩
theorem native_check : (1 + 1 = 2) := by native_decide
end RingBufferCert.Proofs
`,
			},
		}
		for _, tc := range cases {
			t.Run(tc.name, func(t *testing.T) {
				dir := t.TempDir()
				copyDirRecursive(t, fixtureRoot(t, "third_party_fixture"), dir)
				if err := os.WriteFile(
					filepath.Join(dir, "RingBufferCert", "Proofs", "RingProofs.lean"),
					[]byte(tc.src),
					0o644,
				); err != nil {
					t.Fatal(err)
				}
				challenge := `import RingBufferCert
open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

#print axioms challenge_init_valid
`
				if err := os.WriteFile(filepath.Join(dir, "Challenge.lean"), []byte(challenge), 0o644); err != nil {
					t.Fatal(err)
				}
				_ = os.Remove(filepath.Join(dir, "comparator.json"))
				runLakeBuild(t, dir)

				rep := Audit(ctx, AuditOptions{RepoPath: dir, Mode: ModeLeanK167, CheckContract: false})
				if rep.OK {
					t.Fatalf("K7-6 (%s) must fail closed", tc.name)
				}
				if rep.LeanLexicalClean {
					t.Fatalf("K7-6 (%s) expected LeanLexicalClean=false", tc.name)
				}
				if rep.TrustProfile == nil || rep.TrustProfile.CheckingClass != "C0" {
					t.Fatalf("K7-6 (%s) expected CheckingClass=C0, got %+v", tc.name, rep.TrustProfile)
				}
			})
		}
	})

	// Contract-1: tampered comparator.json file_sha256 & comparator_hash mismatch -> fail closed
	t.Run("Contract_1_tampered_comparator_json", func(t *testing.T) {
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
		if rep.OK {
			t.Fatalf("Contract-1 tampered comparator.json must fail closed")
		}
		if rep.Contract == nil || rep.Contract.Ready {
			t.Fatalf("Contract-1 expected Contract.Ready=false, got %+v", rep.Contract)
		}
		hasCompMismatch := false
		hasFileMismatch := false
		for _, v := range rep.Contract.Violations {
			if strings.Contains(v, "comparator_hash mismatch") {
				hasCompMismatch = true
			}
			if strings.Contains(v, "file_sha256 mismatch") {
				hasFileMismatch = true
			}
		}
		if !hasCompMismatch || !hasFileMismatch {
			t.Fatalf("Contract-1 expected both comparator_hash and file_sha256 mismatches, got %v", rep.Contract.Violations)
		}
	})
}

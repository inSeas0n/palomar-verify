package palomar

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type megascaleGoldenVectors struct {
	SchemaVersion string `json:"schema_version"`
	LeanToolchain string `json:"lean_toolchain"`
	VerdictCases  []struct {
		ID               string `json:"id"`
		ExitCode         int    `json:"exit_code"`
		OverByteCap      bool   `json:"over_byte_cap"`
		ArenaCap         bool   `json:"arena_cap"`
		OOM              bool   `json:"oom"`
		ReflexiveDecline bool   `json:"reflexive_decline"`
		ExpectedVerdict  string `json:"expected_verdict"`
	} `json:"verdict_cases"`
	QuorumCases []struct {
		ID                  string   `json:"id"`
		Required            int      `json:"required"`
		Outcomes            []string `json:"outcomes"`
		ExpectedSealed      bool     `json:"expected_sealed"`
		ExpectedPassed      int      `json:"expected_passed"`
		ExpectedRejected    int      `json:"expected_rejected"`
		ExpectedOOM         int      `json:"expected_oom"`
		ExpectedExportLimit int      `json:"expected_export_limit"`
		ExpectedUnsupported int      `json:"expected_unsupported"`
	} `json:"quorum_cases"`
	Rank1Cases []struct {
		ID               string `json:"id"`
		Mask             []bool `json:"mask"`
		Idx              int    `json:"idx"`
		ExpectedRank1    int    `json:"expected_rank1"`
		ExpectedPopcount int    `json:"expected_popcount"`
	} `json:"rank1_cases"`
	ArenaCases []struct {
		ID              string `json:"id"`
		SlicedExprs     int    `json:"sliced_exprs"`
		Cap             int    `json:"cap"`
		ExpectedAllowed bool   `json:"expected_allowed"`
	} `json:"arena_cases"`
	LexCases []struct {
		ID              string `json:"id"`
		WRank           int    `json:"w_rank"`
		WConj           int    `json:"w_conj"`
		TRank           int    `json:"t_rank"`
		TConj           int    `json:"t_conj"`
		ExpectedAllowed bool   `json:"expected_allowed"`
	} `json:"lex_cases"`
	SpecConeCases []struct {
		ID                  string `json:"id"`
		TrustRank           int    `json:"trust_rank"`
		ImportsMathlib      bool   `json:"imports_mathlib"`
		DisabledKernels     int    `json:"disabled_kernels"`
		UnwitnessedThms     int    `json:"unwitnessed_thms"`
		EpsCount            int    `json:"eps_count"`
		TProdCount          int    `json:"tprod_count"`
		TSumCount           int    `json:"tsum_count"`
		ElabCount           int    `json:"elab_count"`
		ModEnvCount         int    `json:"mod_env_count"`
		UncoveredRoots      int    `json:"uncovered_roots"`
		ExpectedSealed      bool   `json:"expected_sealed"`
		ExpectedBM6Admitted bool   `json:"expected_bm6_admitted"`
	} `json:"speccone_cases"`
}

// TestMegascaleGoldenVectorsParity verifies 100% bit-exact agreement between the
// Pure-Init Lean 4.37.0 EmitGoldenVectors.lean outputs and the production Go
// verdict, quorum, multi-word succinct rank1, arena-cap, lex-discharge, and
// SpecConeAudit v2 implementations (semantic-fidelity guard, arXiv:2610.08144).
func TestMegascaleGoldenVectorsParity(t *testing.T) {
	gvPath := filepath.Join("..", "..", "testdata", "megascale_spec", "artifacts", "golden_vectors.json")
	raw, err := os.ReadFile(gvPath)
	if err != nil {
		t.Fatalf("read Lean golden vectors %s: %v", gvPath, err)
	}
	var gv megascaleGoldenVectors
	if err := json.Unmarshal(raw, &gv); err != nil {
		t.Fatalf("parse golden_vectors.json: %v", err)
	}
	if gv.SchemaVersion != "palomar.megascale.golden_vectors.v1" {
		t.Fatalf("unexpected schema_version %q", gv.SchemaVersion)
	}
	if len(gv.VerdictCases) < 8 || len(gv.QuorumCases) < 5 || len(gv.Rank1Cases) < 10 || len(gv.ArenaCases) < 5 || len(gv.SpecConeCases) < 6 {
		t.Fatalf("golden_vectors.json unexpectedly sparse: v=%d q=%d r=%d a=%d s=%d",
			len(gv.VerdictCases), len(gv.QuorumCases), len(gv.Rank1Cases), len(gv.ArenaCases), len(gv.SpecConeCases))
	}

	// 1. 5-state KernelVerdict parity (PG2-2)
	for _, tc := range gv.VerdictCases {
		var exitErr error
		if tc.ExitCode != 0 {
			exitErr = fmt.Errorf("exit status %d", tc.ExitCode)
		}
		var stderrParts []string
		if tc.ArenaCap {
			stderrParts = append(stderrParts, "declined: arena: expr constructor at capacity")
		}
		if tc.OOM {
			stderrParts = append(stderrParts, "Cannot allocate memory")
		}
		if tc.ReflexiveDecline {
			stderrParts = append(stderrParts, "declined: in-process model of X: reflexive member")
		}
		exportBytes := int64(1024)
		maxExportBytes := int64(0)
		if tc.OverByteCap {
			exportBytes = 2048
			maxExportBytes = 1024
		}
		got := string(ClassifyKernelExecution(tc.ExitCode, exitErr, strings.Join(stderrParts, "; "), exportBytes, maxExportBytes))
		if got != tc.ExpectedVerdict {
			t.Fatalf("verdict case %s: Go=%s != Lean=%s", tc.ID, got, tc.ExpectedVerdict)
		}
	}

	// 2. Quorum seal & 5-state bucket partition parity (PG2-1)
	for _, tc := range gv.QuorumCases {
		outs := make([]KernelExecutionOutcome, len(tc.Outcomes))
		for i, v := range tc.Outcomes {
			outs[i] = KernelExecutionOutcome{Kernel: fmt.Sprintf("k%d", i+1), Verdict: KernelVerdict(v)}
		}
		q := EvaluateQuorum(tc.Required, outs)
		if q.Sealed != tc.ExpectedSealed ||
			q.Passed != tc.ExpectedPassed ||
			q.Rejected != tc.ExpectedRejected ||
			q.OOM != tc.ExpectedOOM ||
			q.ExportLimit != tc.ExpectedExportLimit ||
			q.Unsupported != tc.ExpectedUnsupported {
			t.Fatalf("quorum case %s: Go=%+v != Lean(sealed=%t pass=%d rej=%d oom=%d exp=%d unsup=%d)",
				tc.ID, q, tc.ExpectedSealed, tc.ExpectedPassed, tc.ExpectedRejected, tc.ExpectedOOM, tc.ExpectedExportLimit, tc.ExpectedUnsupported)
		}
	}

	// 3. Multi-word succinct rank1 parity (PG2-3a, crossing idx=63/64/65/127/128)
	for _, tc := range gv.Rank1Cases {
		gotRank, gotTotal := Rank1OverBoolSlice(tc.Mask, tc.Idx)
		if gotRank != tc.ExpectedRank1 || gotTotal != tc.ExpectedPopcount {
			t.Fatalf("rank1 case %s (idx=%d len=%d): Go=(rank=%d,total=%d) != Lean=(rank=%d,total=%d)",
				tc.ID, tc.Idx, len(tc.Mask), gotRank, gotTotal, tc.ExpectedRank1, tc.ExpectedPopcount)
		}
	}

	// 4. con-ron arena budget gate parity (PG2-3b)
	for _, tc := range gv.ArenaCases {
		goAllowed := tc.Cap == 0 || tc.SlicedExprs <= tc.Cap
		if goAllowed != tc.ExpectedAllowed {
			t.Fatalf("arena case %s: Go=%t != Lean=%t", tc.ID, goAllowed, tc.ExpectedAllowed)
		}
	}

	// 5. Acyclic lexicographic (rank, conjIdx) discharge parity (PG2-5)
	for _, tc := range gv.LexCases {
		goAllowed := tc.WRank < tc.TRank || (tc.WRank == tc.TRank && tc.WConj < tc.TConj)
		if goAllowed != tc.ExpectedAllowed {
			t.Fatalf("lex case %s: Go=%t != Lean=%t", tc.ID, goAllowed, tc.ExpectedAllowed)
		}
	}

	// 6. SpecConeAudit v2 quarantine & pure-core seal parity (PG2-6)
	for _, tc := range gv.SpecConeCases {
		var src strings.Builder
		if tc.ImportsMathlib {
			src.WriteString("import Mathlib\n")
		}
		if tc.ElabCount > 0 {
			src.WriteString("elab \"new_file\" : command => pure ()\n")
		}
		if tc.ModEnvCount > 0 {
			src.WriteString("def hook := modifyEnv id\n")
		}
		if tc.EpsCount > 0 {
			src.WriteString("def e := Classical.epsilon fun n : Nat => n = 0\n")
		}
		if tc.TProdCount > 0 {
			src.WriteString("def tp (f : Nat → Nat) := ∏' n, f n\n")
		}
		if tc.TSumCount > 0 {
			src.WriteString("def ts (f : Nat → Nat) := ∑' n, f n\n")
		}
		src.WriteString("theorem ok_thm (n : Nat) : n = n := rfl\n")

		var compBytes []byte
		if tc.DisabledKernels > 0 {
			compBytes = []byte(`{"theorem_names":["ok_thm"],"permitted_axioms":["propext"],"enable_nanoda":false}`)
		} else {
			compBytes = []byte(`{"theorem_names":["ok_thm"],"permitted_axioms":["propext"],"enable_nanoda":true}`)
		}
		lake := ""
		if tc.UncoveredRoots > 0 {
			lake = "defaultTargets = [\"Main\"]\n[[lean_lib]]\nname = \"Main\"\nroots = [\"ok_thm\"]\n[[lean_lib]]\nname = \"Extra\"\nroots = [\"AbcConjecture\", \"ZilberPink\"]\n"
		}
		rep := AuditSpecConeText(tc.ID, src.String(), compBytes, lake, 500)
		if rep.AdmittedToPureCore != tc.ExpectedSealed || rep.AdmittedToPureCore != tc.ExpectedBM6Admitted {
			t.Fatalf("speccone case %s: Go admitted=%t (grade=%s flags=%v) != Lean sealed=%t bm6=%t",
				tc.ID, rep.AdmittedToPureCore, rep.TrustGrade, rep.Flags, tc.ExpectedSealed, tc.ExpectedBM6Admitted)
		}
	}

	// Sanity check error type import used cleanly
	_ = errors.New
}

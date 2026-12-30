package palomar

import (
	"slices"
	"testing"
)

func TestAuditSpecConeV2DetectsGLnPatternsAndDischargesLLC(t *testing.T) {
	glnLike := `import Mathlib

elab "new_file" m:(ppSpace ident)? : command => do
  modifyEnv (·.setMainModule m.getId)

namespace LocalCorrespondence
def IsLocalLanglandsData (a : Nat) : Prop := a = a
def LLC : Prop := (∃ a, IsLocalLanglandsData a)
end LocalCorrespondence

noncomputable def toGL (x : Nat) : Nat := Classical.epsilon fun y => y = x
noncomputable def badProd (f : Nat → Nat) : Nat := ∏' n, f n
noncomputable def badSum (f : Nat → Nat) : Nat := ∑' n, f n

namespace Results
theorem words : LocalCorrespondence.LLC := sorry
theorem ramanujan : (∀ a, LocalCorrespondence.IsLocalLanglandsData a → True) := sorry
theorem rh_bundle : (∀ a, UnwitnessedPred a → True) ∧ _root_.RiemannHypothesis := sorry
end Results
`
	comp := []byte(`{
		"theorem_names": ["Results.words", "Results.ramanujan", "Foo._proof_1"],
		"permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
		"enable_nanoda": false
	}`)
	lake := `
defaultTargets = ["Top1"]
[[lean_lib]]
name = "Top1"
roots = ["Results"]

[[lean_lib]]
name = "s17_L0"
roots = ["AbcConjecture", "ZilberPink"]
`

	rep := AuditSpecConeText("gln_fixture", glnLike, comp, lake, 500)

	if rep.ClassicalEpsilonCount != 1 {
		t.Fatalf("expected 1 Classical.epsilon, got %d", rep.ClassicalEpsilonCount)
	}
	if rep.TProdCount != 1 || rep.TSumCount != 1 {
		t.Fatalf("expected tprod=1 tsum=1, got %d %d", rep.TProdCount, rep.TSumCount)
	}
	if rep.ElabCount != 1 || rep.ModifyEnvCount != 1 {
		t.Fatalf("expected elab=1 modifyEnv=1, got %d %d", rep.ElabCount, rep.ModifyEnvCount)
	}
	// LocalCorrespondence.IsLocalLanglandsData MUST be discharged by Results.words -> LLC (PG2-5)
	if len(rep.DischargedAntecedents) != 1 || rep.DischargedAntecedents[0].Predicate != "LocalCorrespondence.IsLocalLanglandsData" {
		t.Fatalf("expected LocalCorrespondence.IsLocalLanglandsData discharged via LLC, got %+v", rep.DischargedAntecedents)
	}
	// UnwitnessedPred MUST remain unwitnessed (PG2-5)
	if !slices.Contains(rep.UnwitnessedAntecedentPreds, "UnwitnessedPred") {
		t.Fatalf("expected UnwitnessedPred flagged, got %v", rep.UnwitnessedAntecedentPreds)
	}
	// _root_.RiemannHypothesis MUST be isolated as MATHLIB_NATIVE_UNCONDITIONAL (PG2-4)
	if len(rep.UnconditionalMathlibConjuncts) != 1 || rep.UnconditionalMathlibConjuncts[0].Conjunct != "_root_.RiemannHypothesis" {
		t.Fatalf("expected _root_.RiemannHypothesis isolated, got %+v", rep.UnconditionalMathlibConjuncts)
	}
	// Lakefile 0% coverage roots AbcConjecture & ZilberPink MUST be flagged (PG2-6)
	if !slices.Contains(rep.LakefileUncoveredRoots, "AbcConjecture") || !slices.Contains(rep.LakefileUncoveredRoots, "ZilberPink") {
		t.Fatalf("expected AbcConjecture & ZilberPink uncovered, got %v", rep.LakefileUncoveredRoots)
	}
	if rep.AdmittedToPureCore {
		t.Fatalf("expected BM-6 quarantine (admitted_to_pure_core=false)")
	}
	if rep.TrustGrade != "DERIVATION_PARTIAL_SPEC_UNAUDITED" {
		t.Fatalf("expected DERIVATION_PARTIAL_SPEC_UNAUDITED, got %s", rep.TrustGrade)
	}
	if rep.DischargedAntecedents[0].WitnessDef != "LocalCorrespondence.LLC" {
		t.Fatalf("expected fully qualified witness_def LocalCorrespondence.LLC, got %q", rep.DischargedAntecedents[0].WitnessDef)
	}
	// Determinism regression guard: 20 repeated audits must yield identical witness_def & receipt_sha256.
	for iter := 0; iter < 20; iter++ {
		again := AuditSpecConeText("gln_fixture", glnLike, comp, lake, 500)
		if again.ReceiptSHA256 != rep.ReceiptSHA256 || again.DischargedAntecedents[0].WitnessDef != "LocalCorrespondence.LLC" {
			t.Fatalf("nondeterministic spec-audit on iter %d: witness=%q receipt=%s vs %s", iter, again.DischargedAntecedents[0].WitnessDef, again.ReceiptSHA256, rep.ReceiptSHA256)
		}
	}
}

func TestAuditSpecConeV2AcceptsPureInitSealedSpec(t *testing.T) {
	pureInit := `theorem add_zero_ok (n : Nat) : n + 0 = n := Nat.add_zero n
`
	comp := []byte(`{"theorem_names": ["add_zero_ok"], "permitted_axioms": ["propext"], "enable_nanoda": true}`)
	rep := AuditSpecConeText("pure_fixture", pureInit, comp, "", 500)
	if !rep.AdmittedToPureCore || rep.TrustGrade != "PURE_INIT_SPEC_SEALED" || rep.TrustRank != 0 {
		t.Fatalf("expected PURE_INIT_SPEC_SEALED, got grade=%s rank=%d admitted=%v flags=%v", rep.TrustGrade, rep.TrustRank, rep.AdmittedToPureCore, rep.Flags)
	}
}

import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 04: asserting a self-discharging antecedent cycle must be refuted. -/
theorem neg_04_self_discharging_cycle :
    strictLexLt 3 1 3 1 = true := by
  rfl

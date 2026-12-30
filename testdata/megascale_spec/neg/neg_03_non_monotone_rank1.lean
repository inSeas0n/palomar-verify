import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 03: asserting non-monotone rank1 inversion on kept indices must be refuted. -/
theorem neg_03_non_monotone_rank1 :
    rank1 [true, false, true] 2 ≤ rank1 [true, false, true] 0 := by
  decide

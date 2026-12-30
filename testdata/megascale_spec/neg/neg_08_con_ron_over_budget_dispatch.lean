import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 08: dispatching con-ron above arena expression budget must be refuted. -/
theorem neg_08_con_ron_over_budget_dispatch :
    arenaBudgetAllows 50000001 50000000 = true := by
  rfl

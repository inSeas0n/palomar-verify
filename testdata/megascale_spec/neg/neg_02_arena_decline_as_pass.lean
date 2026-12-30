import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 02: classifying an arena capacity decline as PASS must be refuted. -/
theorem neg_02_arena_decline_as_pass :
    classifyKernelVerdict 2 false true false false = KernelVerdict.pass := by
  rfl

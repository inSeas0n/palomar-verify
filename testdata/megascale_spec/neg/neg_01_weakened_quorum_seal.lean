import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 01: weakened quorum seal admitting NO_VERDICT_EXPORT_LIMIT must be refuted. -/
theorem neg_01_weakened_quorum_seal :
    quorumSealed 4 [
      KernelVerdict.pass,
      KernelVerdict.pass,
      KernelVerdict.pass,
      KernelVerdict.noVerdictExportLimit
    ] = true := by
  rfl

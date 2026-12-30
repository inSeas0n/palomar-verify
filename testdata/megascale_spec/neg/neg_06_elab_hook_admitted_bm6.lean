import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 06: admitting an elab/modifyEnv hook into BM-6 must be refuted. -/
theorem neg_06_elab_hook_admitted_bm6 :
    bm6Admitted {
      trustRank := 0, importsMathlib := false, disabledKernels := 0, unwitnessedThms := 0,
      epsCount := 0, tprodCount := 0, tsumCount := 0, elabCount := 1, modEnvCount := 1,
      uncoveredRoots := 0, customDefsTotal := 1, maxSpecRatioPct := 500, thmDenom := 1
    } = true := by
  rfl

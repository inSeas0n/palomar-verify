import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 05: admitting a Classical.epsilon trap into BM-6 must be refuted. -/
theorem neg_05_epsilon_admitted_bm6 :
    bm6Admitted {
      trustRank := 0, importsMathlib := false, disabledKernels := 0, unwitnessedThms := 0,
      epsCount := 1, tprodCount := 0, tsumCount := 0, elabCount := 0, modEnvCount := 0,
      uncoveredRoots := 0, customDefsTotal := 1, maxSpecRatioPct := 500, thmDenom := 1
    } = true := by
  rfl

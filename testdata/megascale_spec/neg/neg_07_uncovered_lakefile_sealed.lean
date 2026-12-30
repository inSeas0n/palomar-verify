import MegascaleVerify

open MegascaleVerify.Spec

/-- Hard-negative control 07: sealing a spec with uncovered lakefile roots must be refuted. -/
theorem neg_07_uncovered_lakefile_sealed :
    specSealed {
      trustRank := 0, importsMathlib := false, disabledKernels := 0, unwitnessedThms := 0,
      epsCount := 0, tprodCount := 0, tsumCount := 0, elabCount := 0, modEnvCount := 0,
      uncoveredRoots := 2, customDefsTotal := 1, maxSpecRatioPct := 500, thmDenom := 1
    } = true := by
  rfl

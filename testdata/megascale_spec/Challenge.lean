import MegascaleVerify

open MegascaleVerify.Spec
open MegascaleVerify.Proofs

theorem challenge_non_vacuity_witness :
    StrictlyTopological [(2, 1), (1, 0)] ∧
    ¬ StrictlyTopological [(1, 2)] ∧
    (∃ x, InCone [(2, 1), (1, 0)] [2] x) ∧
    quorumSealed 4 [KernelVerdict.pass, KernelVerdict.pass, KernelVerdict.pass, KernelVerdict.pass] = true ∧
    quorumSealed 4 [KernelVerdict.pass, KernelVerdict.pass, KernelVerdict.pass, KernelVerdict.noVerdictExportLimit] = false ∧
    HasSpecTrap { trustRank := 0, importsMathlib := false, disabledKernels := 0, unwitnessedThms := 0,
                  epsCount := 1, tprodCount := 0, tsumCount := 0, elabCount := 0, modEnvCount := 0,
                  uncoveredRoots := 0, customDefsTotal := 0, maxSpecRatioPct := 500, thmDenom := 1 } ∧
    ¬ HasSpecTrap { trustRank := 0, importsMathlib := false, disabledKernels := 0, unwitnessedThms := 0,
                    epsCount := 0, tprodCount := 0, tsumCount := 0, elabCount := 0, modEnvCount := 0,
                    uncoveredRoots := 0, customDefsTotal := 0, maxSpecRatioPct := 500, thmDenom := 1 } ∧
    specSealed { trustRank := 0, importsMathlib := false, disabledKernels := 0, unwitnessedThms := 0,
                 epsCount := 0, tprodCount := 0, tsumCount := 0, elabCount := 0, modEnvCount := 0,
                 uncoveredRoots := 0, customDefsTotal := 1, maxSpecRatioPct := 500, thmDenom := 1 } = true :=
  non_vacuity_witness

theorem challenge_quorum_sealed_iff_all_passed (required : Nat) (outcomes : List KernelVerdict) :
    (quorumSealed required outcomes = true ↔
      (0 < required ∧
       required ≤ countVerdict KernelVerdict.pass outcomes ∧
       countVerdict KernelVerdict.reject outcomes = 0 ∧
       countVerdict KernelVerdict.noVerdictOOM outcomes = 0 ∧
       countVerdict KernelVerdict.noVerdictExportLimit outcomes = 0 ∧
       countVerdict KernelVerdict.noVerdictUnsupported outcomes = 0)) ∧
    (countVerdict KernelVerdict.pass outcomes +
     countVerdict KernelVerdict.reject outcomes +
     countVerdict KernelVerdict.noVerdictOOM outcomes +
     countVerdict KernelVerdict.noVerdictExportLimit outcomes +
     countVerdict KernelVerdict.noVerdictUnsupported outcomes = outcomes.length) :=
  quorum_sealed_iff_all_passed required outcomes

theorem challenge_mit_decline_never_pass_or_reject
    (exitCode : Nat) (oom reflexive : Bool) (hNonZero : exitCode ≠ 0) :
    (classifyKernelVerdict exitCode false true oom reflexive = KernelVerdict.noVerdictExportLimit ∧
     classifyKernelVerdict exitCode false true oom reflexive ≠ KernelVerdict.pass ∧
     classifyKernelVerdict exitCode false true oom reflexive ≠ KernelVerdict.reject) ∧
    (classifyKernelVerdict exitCode true false oom reflexive = KernelVerdict.noVerdictExportLimit ∧
     classifyKernelVerdict exitCode true false oom reflexive ≠ KernelVerdict.pass ∧
     classifyKernelVerdict exitCode true false oom reflexive ≠ KernelVerdict.reject) ∧
    (classifyKernelVerdict 2 false false false true = KernelVerdict.noVerdictUnsupported ∧
     classifyKernelVerdict 2 false false false true ≠ KernelVerdict.pass ∧
     classifyKernelVerdict 2 false false false true ≠ KernelVerdict.reject) :=
  mit_decline_never_pass_or_reject exitCode oom reflexive hNonZero

theorem challenge_rank1_strict_mono (bs : List Bool) (i j : Nat)
    (hlt : i < j) (hkept : bitAt bs i = true) :
    rank1 bs i < rank1 bs j :=
  rank1_strict_mono bs i j hlt hkept

theorem challenge_rank1_injective_on_kept (bs : List Bool) (i j : Nat)
    (hi : bitAt bs i = true) (hj : bitAt bs j = true) :
    (rank1 bs i = rank1 bs j → i = j) ∧
    rank1 bs i < popcount bs ∧
    rank1 bs j < popcount bs :=
  rank1_injective_on_kept bs i j hi hj

theorem challenge_reverse_pass_preserves_topological_cone
    (edges : List (Nat × Nat)) (seeds : List Nat) (n : Nat)
    (htopo : StrictlyTopological edges)
    (hbound : ∀ s, s ∈ seeds → s ≤ n) :
    ∀ x, InCone edges seeds x → x ∈ reverseSweep edges n seeds :=
  reverse_pass_preserves_topological_cone edges seeds n htopo hbound

theorem challenge_arena_budget_gate_sound (bs : List Bool) (cap : Nat) (hpos : 0 < cap) :
    (arenaBudgetAllows (popcount bs) cap = true ↔ popcount bs ≤ cap) ∧
    (cap < popcount bs → arenaBudgetAllows (popcount bs) cap = false) :=
  arena_budget_gate_sound bs cap hpos

theorem challenge_mathlib_conjunct_isolated_while_file_quarantined
    (s : SpecConeState) (hMathlib : s.importsMathlib = true) :
    isUnconditionalMathlibConjunct true false false = true ∧
    specSealed s = false ∧
    bm6Admitted s = false :=
  mathlib_conjunct_isolated_while_file_quarantined s hMathlib

theorem challenge_acyclic_discharge_prevents_self_cycle
    (r1 c1 r2 c2 r3 c3 : Nat) :
    strictLexLt r1 c1 r1 c1 = false ∧
    (strictLexLt r1 c1 r2 c2 = true → strictLexLt r2 c2 r1 c1 = false) ∧
    (strictLexLt r1 c1 r2 c2 = true → strictLexLt r2 c2 r3 c3 = true → strictLexLt r1 c1 r3 c3 = true) :=
  acyclic_discharge_prevents_self_cycle r1 c1 r2 c2 r3 c3

theorem challenge_trap_blocks_spec_seal_and_bm6
    (s : SpecConeState) (htrap : HasSpecTrap s) :
    specSealed s = false ∧ bm6Admitted s = false :=
  trap_blocks_spec_seal_and_bm6 s htrap

#print axioms challenge_non_vacuity_witness
#print axioms challenge_quorum_sealed_iff_all_passed
#print axioms challenge_mit_decline_never_pass_or_reject
#print axioms challenge_rank1_strict_mono
#print axioms challenge_rank1_injective_on_kept
#print axioms challenge_reverse_pass_preserves_topological_cone
#print axioms challenge_arena_budget_gate_sound
#print axioms challenge_mathlib_conjunct_isolated_while_file_quarantined
#print axioms challenge_acyclic_discharge_prevents_self_cycle
#print axioms challenge_trap_blocks_spec_seal_and_bm6

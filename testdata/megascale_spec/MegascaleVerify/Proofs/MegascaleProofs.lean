import MegascaleVerify.Spec.MegascaleSpec

/-!
  MegascaleVerify.Proofs.MegascaleProofs — Constructive Soundness Proofs
  Pure-Init Lean 4.37.0 (0 Mathlib, <= {propext}, 0 Classical.choice,
  0 Quot.sound, 0 sorryAx, 0 native_decide, 0 grind).
-/

namespace MegascaleVerify.Proofs

open MegascaleVerify.Spec

private theorem add_one_push (x y : Nat) : (1 + x) + y = 1 + (x + y) :=
  Nat.add_assoc 1 x y

private theorem add_one_mid (x y : Nat) : x + (1 + y) = 1 + (x + y) := by
  rw [← Nat.add_assoc, Nat.add_comm x 1, Nat.add_assoc]

/-- Partition conservation: the 5 verdict buckets sum exactly to `outcomes.length`. -/
theorem verdict_partition_conservation (outcomes : List KernelVerdict) :
    countVerdict KernelVerdict.pass outcomes +
    countVerdict KernelVerdict.reject outcomes +
    countVerdict KernelVerdict.noVerdictOOM outcomes +
    countVerdict KernelVerdict.noVerdictExportLimit outcomes +
    countVerdict KernelVerdict.noVerdictUnsupported outcomes = outcomes.length := by
  induction outcomes with
  | nil => rfl
  | cons v vs ih =>
    cases v
    · simp only [countVerdict, List.length_cons, ↓reduceIte, reduceCtorEq, Nat.zero_add]
      rw [add_one_push, add_one_push, add_one_push, add_one_push, ih, Nat.add_comm]
    · simp only [countVerdict, List.length_cons, ↓reduceIte, reduceCtorEq, Nat.zero_add]
      rw [add_one_mid, add_one_push, add_one_push, add_one_push, ih, Nat.add_comm]
    · simp only [countVerdict, List.length_cons, ↓reduceIte, reduceCtorEq, Nat.zero_add]
      rw [add_one_mid, add_one_push, add_one_push, ih, Nat.add_comm]
    · simp only [countVerdict, List.length_cons, ↓reduceIte, reduceCtorEq, Nat.zero_add]
      rw [add_one_mid, add_one_push, ih, Nat.add_comm]
    · simp only [countVerdict, List.length_cons, ↓reduceIte, reduceCtorEq, Nat.zero_add]
      rw [add_one_mid, ih, Nat.add_comm]

/-- Law PG2-1: Multi-kernel quorum seals iff `required > 0`, at least `required` kernels
    passed, and all four non-pass buckets (reject, OOM, export-limit, unsupported) are zero. -/
theorem quorum_sealed_iff_all_passed (required : Nat) (outcomes : List KernelVerdict) :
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
     countVerdict KernelVerdict.noVerdictUnsupported outcomes = outcomes.length) := by
  refine ⟨?_, verdict_partition_conservation outcomes⟩
  unfold quorumSealed
  simp only [decide_eq_true_eq]

/-- Law PG2-2: Arena-capacity limits, byte-budget overflows, and exit-2 reflexive declines
    always classify into dedicated `NO_VERDICT_*` states strictly disjoint from `PASS` and `REJECT`. -/
theorem mit_decline_never_pass_or_reject
    (exitCode : Nat) (oom reflexive : Bool)
    (hNonZero : exitCode ≠ 0) :
    (classifyKernelVerdict exitCode false true oom reflexive = KernelVerdict.noVerdictExportLimit ∧
     classifyKernelVerdict exitCode false true oom reflexive ≠ KernelVerdict.pass ∧
     classifyKernelVerdict exitCode false true oom reflexive ≠ KernelVerdict.reject) ∧
    (classifyKernelVerdict exitCode true false oom reflexive = KernelVerdict.noVerdictExportLimit ∧
     classifyKernelVerdict exitCode true false oom reflexive ≠ KernelVerdict.pass ∧
     classifyKernelVerdict exitCode true false oom reflexive ≠ KernelVerdict.reject) ∧
    (classifyKernelVerdict 2 false false false true = KernelVerdict.noVerdictUnsupported ∧
     classifyKernelVerdict 2 false false false true ≠ KernelVerdict.pass ∧
     classifyKernelVerdict 2 false false false true ≠ KernelVerdict.reject) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · simp [classifyKernelVerdict, hNonZero]
  · simp [classifyKernelVerdict, hNonZero]
  · simp [classifyKernelVerdict, hNonZero]
  · simp [classifyKernelVerdict]
  · simp [classifyKernelVerdict]
  · simp [classifyKernelVerdict]
  · rfl
  · decide
  · decide

/-- Helper: `rank1 bs i` never exceeds total `popcount bs`. -/
theorem rank1_le_popcount (bs : List Bool) (i : Nat) : rank1 bs i ≤ popcount bs := by
  induction bs generalizing i with
  | nil => exact Nat.le_refl 0
  | cons b rest ih =>
    cases i with
    | zero => exact Nat.zero_le _
    | succ i' =>
      cases b
      · exact ih i'
      · exact Nat.add_le_add_right (ih i') 1

/-- Helper: any kept index `i` maps strictly inside `{0, ..., popcount bs - 1}`. -/
theorem rank1_lt_popcount_of_kept (bs : List Bool) (i : Nat) (hkept : bitAt bs i = true) :
    rank1 bs i < popcount bs := by
  induction bs generalizing i with
  | nil => cases hkept
  | cons b rest ih =>
    cases i with
    | zero =>
      cases b
      · cases hkept
      · exact Nat.zero_lt_succ (popcount rest)
    | succ i' =>
      cases b
      · exact ih i' hkept
      · exact Nat.add_lt_add_right (ih i' hkept) 1

/-- Law PG2-3a (Strict Monotonicity): for any kept index `i < j`, `rank1 bs i < rank1 bs j`. -/
theorem rank1_strict_mono (bs : List Bool) (i j : Nat)
    (hlt : i < j) (hkept : bitAt bs i = true) :
    rank1 bs i < rank1 bs j := by
  induction bs generalizing i j with
  | nil => cases hkept
  | cons b rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero 0 hlt)
      | succ j' =>
        cases b
        · cases hkept
        · exact Nat.zero_lt_succ (rank1 rest j')
    | succ i' =>
      cases j with
      | zero => exact False.elim (Nat.not_lt_zero _ hlt)
      | succ j' =>
        have hlt' : i' < j' := Nat.lt_of_succ_lt_succ hlt
        cases b
        · exact ih i' j' hlt' hkept
        · exact Nat.add_lt_add_right (ih i' j' hlt' hkept) 1

/-- Law PG2-3a (Injectivity & Dense Image): `rank1` is injective on kept indices and lands in
    `{0, ..., popcount bs - 1}`. -/
theorem rank1_injective_on_kept (bs : List Bool) (i j : Nat)
    (hi : bitAt bs i = true) (hj : bitAt bs j = true) :
    (rank1 bs i = rank1 bs j → i = j) ∧
    rank1 bs i < popcount bs ∧
    rank1 bs j < popcount bs := by
  refine ⟨?_, rank1_lt_popcount_of_kept bs i hi, rank1_lt_popcount_of_kept bs j hj⟩
  intro heq
  rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
  · exact False.elim (Nat.ne_of_lt (rank1_strict_mono bs i j hlt hi) heq)
  · rfl
  · exact False.elim (Nat.ne_of_gt (rank1_strict_mono bs j i hgt hj) heq)

private theorem mem_outNeighbors_iff (u v : Nat) (edges : List (Nat × Nat)) :
    v ∈ outNeighbors u edges ↔ (u, v) ∈ edges := by
  induction edges with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons e es ih =>
    rcases e with ⟨src, dst⟩
    unfold outNeighbors
    cases Nat.decEq src u with
    | isTrue hsrc =>
      subst hsrc
      simp only [↓reduceIte, List.mem_cons, Prod.mk.injEq, true_and]
      exact ⟨fun h => h.imp id ih.mp, fun h => h.imp id ih.mpr⟩
    | isFalse hsrc =>
      simp only [hsrc, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro h; exact Or.inr (ih.mp h)
      · intro h
        rcases h with ⟨heq, _⟩ | htail
        · exact False.elim (hsrc heq.symm)
        · exact ih.mpr htail

private theorem memNat_eq_true_iff (x : Nat) (xs : List Nat) :
    memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
    constructor
    · intro h; cases h
    · intro h; cases h
  | cons y ys ih =>
    unfold memNat
    cases Nat.decEq x y with
    | isTrue hxy =>
      subst hxy
      simp only [↓reduceIte]
      exact ⟨fun _ => List.Mem.head ys, fun _ => trivial⟩
    | isFalse hxy =>
      simp only [hxy, ↓reduceIte]
      constructor
      · intro h; exact List.Mem.tail y (ih.mp h)
      · intro h
        cases h with
        | head => exact False.elim (hxy rfl)
        | tail _ htl => exact ih.mpr htl

private theorem mem_stepReverse_mono (edges : List (Nat × Nat)) (u x : Nat) (kept : List Nat)
    (hx : x ∈ kept) : x ∈ stepReverse edges u kept := by
  unfold stepReverse
  cases h : memNat u kept
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hx
  · simp only [↓reduceIte]
    exact List.mem_append_right _ hx

private theorem mem_reverseSweep_mono (edges : List (Nat × Nat)) (n x : Nat) (kept : List Nat)
    (hx : x ∈ kept) : x ∈ reverseSweep edges n kept := by
  induction n generalizing kept with
  | zero => exact mem_stepReverse_mono edges 0 x kept hx
  | succ n' ih => exact ih (stepReverse edges (n' + 1) kept) (mem_stepReverse_mono edges (n' + 1) x kept hx)

private def ClosedAbove (edges : List (Nat × Nat)) (kept : List Nat) (k : Nat) : Prop :=
  ∀ u v, k < u → u ∈ kept → (u, v) ∈ edges → v ∈ kept

private theorem stepReverse_lowers_boundary
    (edges : List (Nat × Nat)) (htopo : StrictlyTopological edges)
    (m : Nat) (kept : List Nat) (hcl : ClosedAbove edges kept m) :
    ∀ u v, m ≤ u → u ∈ stepReverse edges m kept → (u, v) ∈ edges → v ∈ stepReverse edges m kept := by
  intro u v hmu hu huv
  have huKept : u ∈ kept := by
    unfold stepReverse at hu
    cases hm : memNat m kept
    · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hu
      exact hu
    · simp only [hm, ↓reduceIte] at hu
      rcases List.mem_append.mp hu with hnew | hold
      · have hmuEdge : (m, u) ∈ edges := (mem_outNeighbors_iff m u edges).mp hnew
        have hlt : u < m := htopo m u hmuEdge
        exact False.elim (Nat.not_lt_of_ge hmu hlt)
      · exact hold
  rcases Nat.eq_or_lt_of_le hmu with rfl | hgt
  · have hmem : memNat m kept = true := (memNat_eq_true_iff m kept).mpr huKept
    unfold stepReverse
    simp only [hmem, ↓reduceIte]
    exact List.mem_append_left kept ((mem_outNeighbors_iff m v edges).mpr huv)
  · exact mem_stepReverse_mono edges m v kept (hcl u v hgt huKept huv)

private theorem reverseSweep_closes_all
    (edges : List (Nat × Nat)) (htopo : StrictlyTopological edges)
    (n : Nat) (kept : List Nat) (hcl : ClosedAbove edges kept n) :
    ∀ u v, u ∈ reverseSweep edges n kept → (u, v) ∈ edges → v ∈ reverseSweep edges n kept := by
  induction n generalizing kept with
  | zero =>
    intro u v hu huv
    exact stepReverse_lowers_boundary edges htopo 0 kept hcl u v (Nat.zero_le u) hu huv
  | succ n' ih =>
    have hcl' : ClosedAbove edges (stepReverse edges (n' + 1) kept) n' := by
      intro u v hgt hu huv
      exact stepReverse_lowers_boundary edges htopo (n' + 1) kept hcl u v hgt hu huv
    exact ih (stepReverse edges (n' + 1) kept) hcl'

/-- Law PG2-3b (Reverse-Pass Closure Soundness): on any strictly topological export graph
    bounded by `n`, a single reverse sweep from `n` down to `0` captures the entire
    transitive dependency cone `InCone edges seeds`. -/
theorem reverse_pass_preserves_topological_cone
    (edges : List (Nat × Nat)) (seeds : List Nat) (n : Nat)
    (htopo : StrictlyTopological edges)
    (hbound : ∀ s, s ∈ seeds → s ≤ n) :
    ∀ x, InCone edges seeds x → x ∈ reverseSweep edges n seeds := by
  have hclInit : ClosedAbove edges seeds n := by
    intro u _ hgt hu _
    exact False.elim (Nat.not_lt_of_ge (hbound u hu) hgt)
  have hclosed := reverseSweep_closes_all edges htopo n seeds hclInit
  intro x hcone
  induction hcone with
  | base hs => exact mem_reverseSweep_mono edges n _ seeds hs
  | step _ huv ih => exact hclosed _ _ ih huv

/-- Law PG2-3b (Arena Budget Gate): when `cap > 0`, `arenaBudgetAllows (popcount bs) cap`
    admits `con-ron` dispatch iff `popcount bs ≤ cap`, and blocks whenever `popcount bs > cap`. -/
theorem arena_budget_gate_sound (bs : List Bool) (cap : Nat) (hpos : 0 < cap) :
    (arenaBudgetAllows (popcount bs) cap = true ↔ popcount bs ≤ cap) ∧
    (cap < popcount bs → arenaBudgetAllows (popcount bs) cap = false) := by
  have hne : cap ≠ 0 := Nat.ne_of_gt hpos
  constructor
  · unfold arenaBudgetAllows
    simp [hne]
  · intro hgt
    unfold arenaBudgetAllows
    simp [hne, Nat.not_le_of_gt hgt]

/-- Law PG2-4: An unshadowed, unguarded `_root_.*` conjunct is isolated as
    `MATHLIB_NATIVE_UNCONDITIONAL` while the enclosing file remains strictly quarantined
    (`specSealed = false ∧ bm6Admitted = false`) whenever `importsMathlib = true` or any trap exists. -/
theorem mathlib_conjunct_isolated_while_file_quarantined
    (s : SpecConeState) (hMathlib : s.importsMathlib = true) :
    isUnconditionalMathlibConjunct true false false = true ∧
    specSealed s = false ∧
    bm6Admitted s = false := by
  refine ⟨rfl, ?_, ?_⟩
  · unfold specSealed
    simp [hMathlib]
  · unfold bm6Admitted specSealed
    simp [hMathlib]

/-- Law PG2-5: Strict lexicographic `(rank, conjIdx)` witness ordering is irreflexive,
    asymmetric, and transitive, ruling out self-discharging and cyclic antecedent chains. -/
theorem acyclic_discharge_prevents_self_cycle
    (r1 c1 r2 c2 r3 c3 : Nat) :
    strictLexLt r1 c1 r1 c1 = false ∧
    (strictLexLt r1 c1 r2 c2 = true → strictLexLt r2 c2 r1 c1 = false) ∧
    (strictLexLt r1 c1 r2 c2 = true → strictLexLt r2 c2 r3 c3 = true → strictLexLt r1 c1 r3 c3 = true) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold strictLexLt
    simp only [decide_eq_false_iff_not]
    intro h
    rcases h with hlt | ⟨_, hlt⟩
    · exact Nat.lt_irrefl r1 hlt
    · exact Nat.lt_irrefl c1 hlt
  · intro h12
    unfold strictLexLt at h12 ⊢
    simp only [decide_eq_true_eq] at h12
    simp only [decide_eq_false_iff_not]
    intro h21
    rcases h12 with hr12 | ⟨rfl, hc12⟩
    · rcases h21 with hr21 | ⟨heq, _⟩
      · exact Nat.lt_asymm hr12 hr21
      · rw [heq] at hr12
        exact Nat.lt_irrefl _ hr12
    · rcases h21 with hr21 | ⟨_, hc21⟩
      · exact Nat.lt_irrefl _ hr21
      · exact Nat.lt_asymm hc12 hc21
  · intro h12 h23
    unfold strictLexLt at h12 h23 ⊢
    simp only [decide_eq_true_eq] at h12 h23 ⊢
    rcases h12 with hr12 | ⟨rfl, hc12⟩
    · rcases h23 with hr23 | ⟨rfl, _⟩
      · exact Or.inl (Nat.lt_trans hr12 hr23)
      · exact Or.inl hr12
    · rcases h23 with hr23 | ⟨rfl, hc23⟩
      · exact Or.inl hr23
      · exact Or.inr ⟨rfl, Nat.lt_trans hc12 hc23⟩

/-- Law PG2-6: Any non-zero `Classical.epsilon`, `tprod`, `tsum`, `elab`, `modifyEnv`,
    or uncovered `lakefile` root strictly blocks both `specSealed` and `bm6Admitted`. -/
theorem trap_blocks_spec_seal_and_bm6
    (s : SpecConeState) (htrap : HasSpecTrap s) :
    specSealed s = false ∧ bm6Admitted s = false := by
  have hFalse : specSealed s = false := by
    unfold specSealed
    simp only [decide_eq_false_iff_not]
    intro h
    rcases h with ⟨_, _, _, _, heps, htprod, htsum, helab, hmod, huncov, _⟩
    rcases htrap with h1 | h2 | h3 | h4 | h5 | h6
    · rw [heps] at h1; exact Nat.not_lt_zero 0 h1
    · rw [htprod] at h2; exact Nat.not_lt_zero 0 h2
    · rw [htsum] at h3; exact Nat.not_lt_zero 0 h3
    · rw [helab] at h4; exact Nat.not_lt_zero 0 h4
    · rw [hmod] at h5; exact Nat.not_lt_zero 0 h5
    · rw [huncov] at h6; exact Nat.not_lt_zero 0 h6
  exact ⟨hFalse, hFalse⟩

/-- Constructive non-vacuity witness confirming every specification predicate admits
    both positive and negative instances (Kernel #8 Refuto witness). -/
theorem non_vacuity_witness :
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
                 uncoveredRoots := 0, customDefsTotal := 1, maxSpecRatioPct := 500, thmDenom := 1 } = true := by
  refine ⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · intro u v hmem
    simp at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  · intro h
    have hlt : 2 < 1 := h 1 2 (List.Mem.head [])
    exact Nat.not_lt_of_ge (by decide : 1 ≤ 2) hlt
  · exact ⟨0, InCone.step (u := 1) (InCone.step (u := 2) (InCone.base (List.Mem.head [])) (List.Mem.head _)) (List.Mem.tail _ (List.Mem.head []))⟩
  · exact Or.inl (Nat.zero_lt_one)
  · unfold HasSpecTrap
    decide

end MegascaleVerify.Proofs

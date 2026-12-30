/-!
  MegascaleVerify.Spec.MegascaleSpec — Pure-Init Lean 4.37.0 Specification
  Self-hosted mathematical specification for `palomar-verify v1.3.0`:
    1. PG2-1: 5-state verdict partition conservation & fail-closed quorum seal
    2. PG2-2: Arena-capacity & exit-2 reflexive declines disjoint from PASS/REJECT
    3. PG2-3a: Succinct `rank1` strict monotonicity & dense bijection on kept IDs
    4. PG2-3b: Reverse single-pass topological cone closure & `con-ron` arena cap gate
    5. PG2-4: Unconditional Mathlib-native conjunct isolation under file quarantine
    6. PG2-5: Acyclic lexicographic `(rank, conjIdx)` antecedent discharge order
    7. PG2-6: Fail-closed `SpecConeAudit v2` trap quarantine (`Classical.epsilon`,
              `tprod`/`tsum`, `elab`/`modifyEnv`, uncovered `lakefile` roots)
-/

namespace MegascaleVerify.Spec

/-- 5-state machine-readable kernel execution verdict (PG2-1 / PG2-2). -/
inductive KernelVerdict where
  | pass
  | reject
  | noVerdictOOM
  | noVerdictExportLimit
  | noVerdictUnsupported
  deriving DecidableEq, Repr

/-- Precedence-ordered 5-state kernel execution classifier matching Go `ClassifyKernelExecution`. -/
def classifyKernelVerdict
    (exitCode : Nat)
    (overByteCap arenaCap oom reflexiveDecline : Bool) : KernelVerdict :=
  if overByteCap then
    KernelVerdict.noVerdictExportLimit
  else if exitCode = 0 then
    KernelVerdict.pass
  else if arenaCap then
    KernelVerdict.noVerdictExportLimit
  else if oom then
    KernelVerdict.noVerdictOOM
  else if reflexiveDecline then
    KernelVerdict.noVerdictUnsupported
  else
    KernelVerdict.reject

/-- Count occurrences of a specific verdict in an outcome list. -/
def countVerdict (target : KernelVerdict) : List KernelVerdict → Nat
  | [] => 0
  | v :: vs => (if v = target then 1 else 0) + countVerdict target vs

/-- Fail-closed multi-kernel quorum seal matching Go `EvaluateQuorum` (PG2-1). -/
def quorumSealed (required : Nat) (outcomes : List KernelVerdict) : Bool :=
  let passed := countVerdict KernelVerdict.pass outcomes
  let rejected := countVerdict KernelVerdict.reject outcomes
  let oom := countVerdict KernelVerdict.noVerdictOOM outcomes
  let expLim := countVerdict KernelVerdict.noVerdictExportLimit outcomes
  let unsup := countVerdict KernelVerdict.noVerdictUnsupported outcomes
  decide (0 < required ∧ required ≤ passed ∧ rejected = 0 ∧ oom = 0 ∧ expLim = 0 ∧ unsup = 0)

/-- Lookup bit at position `i` in a bitset mask `bs`. -/
def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => bitAt bs n

/-- Total number of set bits in `bs`. -/
def popcount : List Bool → Nat
  | [] => 0
  | true :: bs => popcount bs + 1
  | false :: bs => popcount bs

/-- Number of set bits strictly before index `i` (O(1) succinct `rank1` model, PG2-3a). -/
def rank1 : List Bool → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | true :: bs, n + 1 => rank1 bs n + 1
  | false :: bs, n + 1 => rank1 bs n

/-- Strictly topological dependency graph: every directed edge `(u, v)` satisfies `v < u`. -/
def StrictlyTopological (edges : List (Nat × Nat)) : Prop :=
  ∀ u v, (u, v) ∈ edges → v < u

/-- Transitive dependency cone reachable from `seeds` along directed edges. -/
inductive InCone (edges : List (Nat × Nat)) (seeds : List Nat) : Nat → Prop where
  | base {u : Nat} : u ∈ seeds → InCone edges seeds u
  | step {u v : Nat} : InCone edges seeds u → (u, v) ∈ edges → InCone edges seeds v

/-- Collect all direct outgoing neighbors `v` of node `u` in `edges`. -/
def outNeighbors (u : Nat) : List (Nat × Nat) → List Nat
  | [] => []
  | (src, dst) :: es =>
    if src = u then dst :: outNeighbors u es else outNeighbors u es

/-- Constructive Boolean membership test on `List Nat`. -/
def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

/-- Single reverse-scan step at node `u`: if `u` is marked kept, mark all direct dependencies. -/
def stepReverse (edges : List (Nat × Nat)) (u : Nat) (kept : List Nat) : List Nat :=
  if memNat u kept then outNeighbors u edges ++ kept else kept

/-- Single reverse pass scanning node IDs strictly from `n` down to `0` (PG2-3b). -/
def reverseSweep (edges : List (Nat × Nat)) : Nat → List Nat → List Nat
  | 0, kept => stepReverse edges 0 kept
  | n + 1, kept => reverseSweep edges n (stepReverse edges (n + 1) kept)

/-- `con-ron` arena-budget admission gate (`cap = 0` means unlimited). -/
def arenaBudgetAllows (slicedExprs cap : Nat) : Bool :=
  decide (cap = 0 ∨ slicedExprs ≤ cap)

/-- Per-conjunct Mathlib-native isolation predicate (PG2-4). -/
def isUnconditionalMathlibConjunct (isMathlibRoot isGuarded isShadowed : Bool) : Bool :=
  isMathlibRoot && !isGuarded && !isShadowed

/-- Strict lexicographic ordering `(wRank, wConj) < (tRank, tConj)` for acyclic discharge (PG2-5). -/
def strictLexLt (wRank wConj tRank tConj : Nat) : Bool :=
  decide (wRank < tRank ∨ (wRank = tRank ∧ wConj < tConj))

/-- SpecConeAudit v2 state matching Go `AuditSpecConeText` (PG2-6). -/
structure SpecConeState where
  trustRank : Nat
  importsMathlib : Bool
  disabledKernels : Nat
  unwitnessedThms : Nat
  epsCount : Nat
  tprodCount : Nat
  tsumCount : Nat
  elabCount : Nat
  modEnvCount : Nat
  uncoveredRoots : Nat
  customDefsTotal : Nat
  maxSpecRatioPct : Nat
  thmDenom : Nat
  deriving DecidableEq, Repr

/-- Fail-closed pure-core specification seal matching Go `specSealed` (PG2-6). -/
def specSealed (s : SpecConeState) : Bool :=
  decide (
    s.trustRank = 0 ∧
    s.importsMathlib = false ∧
    s.disabledKernels = 0 ∧
    s.unwitnessedThms = 0 ∧
    s.epsCount = 0 ∧
    s.tprodCount = 0 ∧
    s.tsumCount = 0 ∧
    s.elabCount = 0 ∧
    s.modEnvCount = 0 ∧
    s.uncoveredRoots = 0 ∧
    s.customDefsTotal * 100 ≤ s.maxSpecRatioPct * s.thmDenom
  )

/-- BM-6 pure-core benchmark admission gate (identical to `specSealed`). -/
def bm6Admitted (s : SpecConeState) : Bool :=
  specSealed s

/-- Presence of any PG2-6 specification trap (`Classical.epsilon`, `tprod`/`tsum`,
    `elab`/`modifyEnv`, or uncovered `lakefile` roots). -/
def HasSpecTrap (s : SpecConeState) : Prop :=
  0 < s.epsCount ∨ 0 < s.tprodCount ∨ 0 < s.tsumCount ∨
  0 < s.elabCount ∨ 0 < s.modEnvCount ∨ 0 < s.uncoveredRoots

end MegascaleVerify.Spec

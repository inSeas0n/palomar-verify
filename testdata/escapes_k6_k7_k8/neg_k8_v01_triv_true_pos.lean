/-!
# Kernel #8 Vacuity Control V01: Trivially True Positive Predicate

Compiles cleanly under Lean 4.37.0 with `0 sorry`, `[]` axioms, `0 partial`,
`0 @[implemented_by]` — passing Palomar Kernels #1-#7 — yet REFUTED by
compiled-`.olean` Refuto Kernel #8 (`refuted_triv_true_pos`).
-/

namespace RefutoVacuity.V01

/-- Misformalized safety predicate holding trivially for every natural number (`x = x ∨ x < 0`). -/
def IsSafePos (x : Nat) : Prop :=
  x = x ∨ x < 0

/-- Passes Kernels #1-#7 with `[]` axioms, yet establishes nothing about `x`. -/
theorem vacuous_pos_theorem (x : Nat) : IsSafePos x :=
  Or.inl rfl

end RefutoVacuity.V01

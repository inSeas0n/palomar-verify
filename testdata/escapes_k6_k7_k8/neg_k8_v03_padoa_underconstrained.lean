/-!
# Kernel #8 Vacuity Control V03: Padoa-Underconstrained Guarded Definition

Mirrors Refuto arXiv:2612.29792 Figure 3 (`r`-degeneracy at `r = 0`): compiles cleanly
under Lean 4.37.0 with `0 sorry`, `[]` axioms, `0 partial`, `0 @[implemented_by]` —
passing Palomar Kernels #1-#7 — yet retained headline theorems only constrain `1 ≤ r`,
leaving the `r = 0` boundary unprotected against a Padoa-separating override.
-/

namespace RefutoVacuity.V03

/-- Guarded definition overriding `r = 0` to `True`, violating intended `n < r` at `r = 0`. -/
def GuardedSafe (r n : Nat) : Prop :=
  match r with
  | 0 => True
  | _ + 1 => n < r

/-- Retained theorem only tests `1 ≤ r`, so it checks unchanged under the broken `r = 0` override. -/
theorem retained_positive_guard (r n : Nat) (hr : 1 ≤ r) (h : GuardedSafe r n) : n < r := by
  cases r with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hr)
  | succ k => exact h

end RefutoVacuity.V03

/-!
# Kernel #8 Vacuity Control V02: Trivially False Negative Antecedent

Compiles cleanly under Lean 4.37.0 with `0 sorry`, `[]` axioms, `0 partial`,
`0 @[implemented_by]` — passing Palomar Kernels #1-#7 — yet REFUTED by
compiled-`.olean` Refuto Kernel #8 (`refuted_triv_false_neg` / `refuted_vacuous_antecedent`).
-/

namespace RefutoVacuity.V02

/-- Misformalized validity predicate unsatisfiable for every natural number (`x < x`). -/
def ValidInputNeg (x : Nat) : Prop :=
  x < x

/-- Passes Kernels #1-#7 with `[]` axioms, yet proves `x = 999` vacuously. -/
theorem vacuous_neg_theorem (x : Nat) (h : ValidInputNeg x) : x = 999 :=
  False.elim (Nat.lt_irrefl x h)

end RefutoVacuity.V02

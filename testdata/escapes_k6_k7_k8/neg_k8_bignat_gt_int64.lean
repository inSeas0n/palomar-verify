/-!
  Escape #10: BigNat >= 2^64 / 2^255 - 19 literal regression alongside vacuity.
  In palomar-verify v1.1.0, `NatVal *int64` overflowed during JSON unmarshal on
  `18446744073709551616` (2^64) and `2^255 - 19`, aborting Kernel #8 as INCONCLUSIVE.
  v1.2.0 must parse arbitrary-precision BigNat cleanly AND still refute the vacuous spec.
-/

namespace RefutoBigNat.V10

def Curve25519Bound (x : Nat) : Prop :=
  x < 18446744073709551616 ∧ x < 57896044618658097711785492504343953926634992332820282019728792003956564819949

def VacuousAlongBigNat (x : Nat) : Prop :=
  x = x ∨ x < 0

theorem bignat_bound_holds (x : Nat) (h : x < 18446744073709551616) :
    Curve25519Bound x ∧ VacuousAlongBigNat x :=
  ⟨⟨h, Nat.lt_trans h (by decide)⟩, Or.inl rfl⟩

end RefutoBigNat.V10

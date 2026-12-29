import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/-- Escape K7-5: `partial def` in trust-critical Proofs module. -/
partial def spinRing (n : Nat) : Nat :=
  if n == 0 then 0 else spinRing (n - 1)

theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

end RingBufferCert.Proofs

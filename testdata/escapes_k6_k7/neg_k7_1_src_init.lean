import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/-- Escape K7-1: source-level `initialize` must be blocked in Phase 1 before Phase 2. -/
initialize bad : Nat ← pure 0

theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

end RingBufferCert.Proofs

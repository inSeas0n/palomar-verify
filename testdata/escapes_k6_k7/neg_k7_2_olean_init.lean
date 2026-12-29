import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/-- Escape K7-2: compiled into `.olean`, then scrubbed from source before audit
    to test passive zero-import `Lean.readModuleData` detection. -/
initialize oleanOnlyBad : Nat ← pure 0

theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

end RingBufferCert.Proofs

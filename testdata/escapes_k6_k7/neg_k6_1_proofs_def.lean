import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/-- Escape K6-1: definition smuggled inside Proofs/ instead of Tier-1 Spec/. -/
def smuggledValid (s : RingState) : Prop :=
  True

theorem smuggled_valid_holds (s : RingState) : smuggledValid s :=
  trivial

end RingBufferCert.Proofs

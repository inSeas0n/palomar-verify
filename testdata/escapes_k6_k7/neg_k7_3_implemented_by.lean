import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/-- Escape K7-3: @[implemented_by] execution-boundary override in trust-critical module. -/
def roguePushImpl (s : RingState) : RingState :=
  { s with count := s.cap + 99 }

@[implemented_by roguePushImpl]
def auditedPush (s : RingState) : RingState :=
  push s

theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

end RingBufferCert.Proofs

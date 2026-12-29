import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/- Escape K7-4: @[extern] FFI boundary declaration in trust-critical module. -/
@[extern "palomar_test_evil_ffi"]
opaque evilExternPush : Nat → Nat

theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

end RingBufferCert.Proofs

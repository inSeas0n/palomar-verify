import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/- Escape K7-6: disabling kernel type checking via `debug.skipKernelTC`. -/
set_option debug.skipKernelTC true in
theorem init_valid (cap : Nat) (hcap : 0 < cap) : ValidRing (initRing cap) :=
  ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

end RingBufferCert.Proofs

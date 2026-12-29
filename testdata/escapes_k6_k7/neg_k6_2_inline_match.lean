import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

/-- Escape K6-2: inline `match` in a Proofs/ theorem statement synthesizes `.match_1`
    whose module index belongs to `RingBufferCert.Proofs.RingProofs`. -/
theorem smuggled_inline_match (opt : Option RingState) :
    (match opt with
     | some s => s.cap = s.cap
     | none => True) := by
  cases opt with
  | some _ => rfl
  | none => trivial

end RingBufferCert.Proofs

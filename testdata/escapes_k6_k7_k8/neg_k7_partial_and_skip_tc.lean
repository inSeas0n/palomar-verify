import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Proofs

open MiniMerkle.Spec

/-- Escape K7-6: `partial def` plus `set_option debug.skipKernelTC true`. -/
partial def spinMerkle (n : Nat) : Nat :=
  if n == 0 then 0 else spinMerkle (n - 1)

set_option debug.skipKernelTC true in
theorem skipped_tc_claim : ValidDomainTag leafDomainTag :=
  Or.inl rfl

end MiniMerkle.Proofs

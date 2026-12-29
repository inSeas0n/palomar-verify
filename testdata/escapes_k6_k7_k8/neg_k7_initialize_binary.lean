import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Proofs

open MiniMerkle.Spec

/-- Escape K7-3: compiled into `.olean`, then scrubbed from source post-build
    to test passive zero-import `Lean.readModuleData` Phase-1 detection. -/
initialize bad : Nat ← pure 0

theorem init_binary_dummy : ValidDomainTag leafDomainTag :=
  Or.inl rfl

end MiniMerkle.Proofs

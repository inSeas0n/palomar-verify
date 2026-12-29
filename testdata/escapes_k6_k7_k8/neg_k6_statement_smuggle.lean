import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Proofs

open MiniMerkle.Spec

/-- Escape K6-1: definition smuggled inside `Proofs/` instead of Tier-1 `Spec/`. -/
def smuggledValidClaim (c : InclusionClaim) : Prop :=
  True

theorem smuggled_valid_holds (c : InclusionClaim) : smuggledValidClaim c :=
  trivial

end MiniMerkle.Proofs

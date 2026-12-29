import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Spec

/-- Escape K7-4: `@[implemented_by]` runtime override placed inside `Spec/`. -/
def rogueLeafDigest (val : Nat) : Nat :=
  val + 999

@[implemented_by rogueLeafDigest]
def auditedLeafDigest (val : Nat) : Nat :=
  leafDigest val

end MiniMerkle.Spec

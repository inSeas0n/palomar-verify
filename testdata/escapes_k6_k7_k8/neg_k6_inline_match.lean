import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Proofs

open MiniMerkle.Spec

/-- Escape K6-2: inline `match` in a `Proofs/` theorem statement synthesizes `.match_1`
    whose module index belongs to `MiniMerkle.Proofs.EscapeProofs`. -/
theorem smuggled_inline_match (opt : Option InclusionClaim) :
    (match opt with
     | some c => c.treeSize = c.treeSize
     | none => True) := by
  cases opt with
  | some _ => rfl
  | none => trivial

end MiniMerkle.Proofs

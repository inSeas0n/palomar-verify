/-
  MiniMerkle.Proofs.MerkleProofs
  Pure-Init machine-checked proofs for RFC 6962 domain separation,
  inclusion-path soundness, claim monotonicity, and explicit non-vacuity.
-/

import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Proofs

open MiniMerkle.Spec

theorem domain_tags_disjoint : leafDomainTag ≠ nodeDomainTag := by
  decide

theorem leaf_node_preimage_disjoint (data : List Nat) (l r : Nat) :
    encodeLeafPreimage data ≠ encodeNodePreimage l r := by
  intro h
  have htag : (encodeLeafPreimage data).domainTag = (encodeNodePreimage l r).domainTag :=
    congrArg TaggedPreimage.domainTag h
  exact domain_tags_disjoint htag

theorem leaf_tag_valid : ValidDomainTag leafDomainTag :=
  Or.inl rfl

theorem node_tag_valid : ValidDomainTag nodeDomainTag :=
  Or.inr rfl

theorem empty_path_root_eq (v : Nat) :
    evalAuditPath (leafDigest v) [] = leafDigest v :=
  rfl

theorem verify_empty_path_self (v : Nat) :
    verifyInclusion v (leafDigest v) [] = true := by
  unfold verifyInclusion evalAuditPath
  exact decide_eq_true (Nat.beq_refl (leafDigest v))

theorem verify_inclusion_sound (v root : Nat) (path : List AuditStep)
    (h : verifyInclusion v root path = true) :
    evalAuditPath (leafDigest v) path = root := by
  unfold verifyInclusion at h
  have hbeq : (evalAuditPath (leafDigest v) path == root) = true :=
    of_decide_eq_true h
  exact Nat.eq_of_beq_eq_true hbeq

theorem append_leaf_preserves_valid (c : InclusionClaim) (h : ValidClaim c) :
    ValidClaim (appendLeaf c) := by
  rcases h with ⟨hpos, hlt, hdepth⟩
  unfold ValidClaim appendLeaf
  refine ⟨Nat.lt_trans hpos (Nat.lt_succ_self c.treeSize),
          Nat.lt_trans hlt (Nat.lt_succ_self c.treeSize),
          Nat.le_trans hdepth (Nat.le_succ c.treeSize)⟩

theorem bounds_preserve_on_append (idx sz : Nat) (h : ValidInclusionBounds idx sz) :
    ValidInclusionBounds idx (sz + 1) := by
  rcases h with ⟨hpos, hlt⟩
  exact ⟨Nat.lt_trans hpos (Nat.lt_succ_self sz), Nat.lt_trans hlt (Nat.lt_succ_self sz)⟩

theorem nonvac_valid_claim_witness :
    ∃ c : InclusionClaim, ValidClaim c ∧ verifyInclusion 42 (leafDigest 42) [] = true :=
  ⟨{ leafIndex := 0, treeSize := 4, proofDepth := 2 },
   ⟨by decide, by decide, by decide⟩,
   verify_empty_path_self 42⟩

end MiniMerkle.Proofs

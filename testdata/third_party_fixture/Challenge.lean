/-
  Challenge.lean — Palomar verification entry point for MiniMerkle.
  Every headline theorem statement references strictly Tier-1 Spec definitions.
-/

import MiniMerkle

open MiniMerkle.Spec

theorem challenge_domain_tags_disjoint :
    leafDomainTag ≠ nodeDomainTag :=
  MiniMerkle.Proofs.domain_tags_disjoint

theorem challenge_leaf_node_preimage_disjoint (data : List Nat) (l r : Nat) :
    encodeLeafPreimage data ≠ encodeNodePreimage l r :=
  MiniMerkle.Proofs.leaf_node_preimage_disjoint data l r

theorem challenge_leaf_tag_valid :
    ValidDomainTag leafDomainTag :=
  MiniMerkle.Proofs.leaf_tag_valid

theorem challenge_node_tag_valid :
    ValidDomainTag nodeDomainTag :=
  MiniMerkle.Proofs.node_tag_valid

theorem challenge_empty_path_root_eq (v : Nat) :
    evalAuditPath (leafDigest v) [] = leafDigest v :=
  MiniMerkle.Proofs.empty_path_root_eq v

theorem challenge_verify_empty_path_self (v : Nat) :
    verifyInclusion v (leafDigest v) [] = true :=
  MiniMerkle.Proofs.verify_empty_path_self v

theorem challenge_verify_inclusion_sound (v root : Nat) (path : List AuditStep)
    (h : verifyInclusion v root path = true) :
    evalAuditPath (leafDigest v) path = root :=
  MiniMerkle.Proofs.verify_inclusion_sound v root path h

theorem challenge_append_leaf_preserves_valid (c : InclusionClaim) (h : ValidClaim c) :
    ValidClaim (appendLeaf c) :=
  MiniMerkle.Proofs.append_leaf_preserves_valid c h

theorem challenge_bounds_preserve_on_append (idx sz : Nat) (h : ValidInclusionBounds idx sz) :
    ValidInclusionBounds idx (sz + 1) :=
  MiniMerkle.Proofs.bounds_preserve_on_append idx sz h

theorem challenge_nonvac_valid_claim_witness :
    ∃ c : InclusionClaim, ValidClaim c ∧ verifyInclusion 42 (leafDigest 42) [] = true :=
  MiniMerkle.Proofs.nonvac_valid_claim_witness

#print axioms challenge_domain_tags_disjoint
#print axioms challenge_leaf_node_preimage_disjoint
#print axioms challenge_leaf_tag_valid
#print axioms challenge_node_tag_valid
#print axioms challenge_empty_path_root_eq
#print axioms challenge_verify_empty_path_self
#print axioms challenge_verify_inclusion_sound
#print axioms challenge_append_leaf_preserves_valid
#print axioms challenge_bounds_preserve_on_append
#print axioms challenge_nonvac_valid_claim_witness

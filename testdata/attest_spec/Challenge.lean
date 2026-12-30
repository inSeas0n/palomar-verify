import ProofCarryingAttest

open ProofCarryingAttest.Spec
open ProofCarryingAttest.Proofs

theorem challenge_pae_frame_injective
    (lt1 lb1 lt2 lb2 : Nat) (t1 b1 t2 b2 : List Nat)
    (ht1 : t1.length = lt1) (ht2 : t2.length = lt2)
    (hEq : paeFrame lt1 t1 lb1 b1 = paeFrame lt2 t2 lb2 b2) :
    lt1 = lt2 ∧ t1 = t2 ∧ lb1 = lb2 ∧ b1 = b2 :=
  pae_frame_injective lt1 lb1 lt2 lb2 t1 b1 t2 b2 ht1 ht2 hEq

theorem challenge_rfc6962_domain_disjoint (leaf left right : List Nat) :
    rfc6962LeafPreimage leaf ≠ rfc6962NodePreimage left right :=
  rfc6962_domain_disjoint leaf left right

theorem challenge_bft_witness_quorum_honest_overlap
    (f n q1 q2 : Nat) (hcfg : BftQuorumConfig f n q1 q2) :
    n + (f + 1) ≤ q1 + q2 :=
  bft_witness_quorum_honest_overlap f n q1 q2 hcfg

theorem challenge_checkpoint_monotonic_no_rollback
    (t0 t1 t2 : Nat) (h01 : MonotonicCheckpoint t0 t1) (h12 : MonotonicCheckpoint t1 t2) :
    MonotonicCheckpoint t0 t2 ∧ ¬ (t2 < t0) :=
  checkpoint_monotonic_no_rollback t0 t1 t2 h01 h12

theorem challenge_admission_fail_closed_monotonic
    (d dsse merk qrm pal8 hyg : Bool) :
    sixLockAdmit d dsse merk qrm pal8 hyg = true ↔
      (d = true ∧ dsse = true ∧ merk = true ∧ qrm = true ∧ pal8 = true ∧ hyg = true) :=
  admission_fail_closed_monotonic d dsse merk qrm pal8 hyg

theorem challenge_non_vacuity_witness :
    (∃ f n q1 q2, BftQuorumConfig f n q1 q2) ∧
    MonotonicCheckpoint 1 5 ∧
    ¬ MonotonicCheckpoint 5 1 ∧
    sixLockAdmit true true true true true true = true ∧
    sixLockAdmit false true true true true true = false :=
  non_vacuity_witness

#print axioms challenge_pae_frame_injective
#print axioms challenge_rfc6962_domain_disjoint
#print axioms challenge_bft_witness_quorum_honest_overlap
#print axioms challenge_checkpoint_monotonic_no_rollback
#print axioms challenge_admission_fail_closed_monotonic
#print axioms challenge_non_vacuity_witness

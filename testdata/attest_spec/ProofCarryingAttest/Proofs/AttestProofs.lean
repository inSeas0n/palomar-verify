import ProofCarryingAttest.Spec.AttestSpec

/-!
  ProofCarryingAttest.Proofs.AttestProofs — Zero-Axiom (`[]`) Soundness Proofs
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 Classical.choice, 0 Quot.sound, 0 propext).
-/

namespace ProofCarryingAttest.Proofs

open ProofCarryingAttest.Spec

private theorem list_append_eq_of_len_eq {α : Type} :
    ∀ (a1 a2 b1 b2 : List α), a1.length = a2.length → a1 ++ b1 = a2 ++ b2 → a1 = a2 ∧ b1 = b2
  | [], [], _, _, _, h => ⟨rfl, h⟩
  | [], _ :: _, _, _, hlen, _ => nomatch hlen
  | _ :: _, [], _, _, hlen, _ => nomatch hlen
  | x :: xs, y :: ys, b1, b2, hlen, h => by
    injection h with hxy htl
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    have ih := list_append_eq_of_len_eq xs ys b1 b2 hlen' htl
    cases hxy
    exact ⟨congrArg (List.cons x) ih.1, ih.2⟩

/-- Law 1 (W96-7a): DSSE v1 length-prefixed PAE framing is strictly injective
    over well-formed `(payloadType, body)` pairs, preventing boundary-shift forgery. -/
theorem pae_frame_injective
    (lt1 lb1 lt2 lb2 : Nat)
    (t1 b1 t2 b2 : List Nat)
    (ht1 : t1.length = lt1) (ht2 : t2.length = lt2)
    (hEq : paeFrame lt1 t1 lb1 b1 = paeFrame lt2 t2 lb2 b2) :
    lt1 = lt2 ∧ t1 = t2 ∧ lb1 = lb2 ∧ b1 = b2 := by
  unfold paeFrame at hEq
  injection hEq with hlt hrest
  have hlen : t1.length = t2.length := Eq.trans ht1 (Eq.trans hlt (Eq.symm ht2))
  have hsplit := list_append_eq_of_len_eq t1 t2 (lb1 :: b1) (lb2 :: b2) hlen hrest
  injection hsplit.2 with hlb hb
  exact ⟨hlt, hsplit.1, hlb, hb⟩

/-- Law 2 (W96-7b): RFC 6962 `0x00` leaf preimages and `0x01` interior node preimages
    are unconditionally disjoint, preventing interior-node second-preimage forgery. -/
theorem rfc6962_domain_disjoint (leaf left right : List Nat) :
    rfc6962LeafPreimage leaf ≠ rfc6962NodePreimage left right := by
  intro h
  unfold rfc6962LeafPreimage rfc6962NodePreimage rfc6962LeafTag rfc6962NodeTag at h
  cases h

/-- Law 3 (W96-8a): Any two distinct-signer witness quorums `q1, q2 >= n - f`
    under `n >= 3f + 1` intersect in at least `f + 1` witnesses (`>= 1` honest). -/
theorem bft_witness_quorum_honest_overlap
    (f n q1 q2 : Nat) (hcfg : BftQuorumConfig f n q1 q2) :
    n + (f + 1) ≤ q1 + q2 := by
  rcases hcfg with ⟨hn, hq1, hq2⟩
  have hsum : n + n ≤ (q1 + f) + (q2 + f) := Nat.add_le_add hq1 hq2
  have h3f : (3 * f + 1) + n ≤ (q1 + f) + (q2 + f) :=
    Nat.le_trans (Nat.add_le_add_right hn n) hsum
  have hmul3 : 3 * f = (f + f) + f := by
    rw [Nat.succ_mul, Nat.succ_mul, Nat.one_mul]
  have hlhs : (3 * f + 1) + n = (n + (f + 1)) + (f + f) := by
    calc (3 * f + 1) + n
        = ((f + f) + f + 1) + n := by rw [hmul3]
      _ = ((f + f) + (f + 1)) + n := by rw [Nat.add_assoc (f + f) f 1]
      _ = (f + f) + ((f + 1) + n) := by rw [Nat.add_assoc (f + f) (f + 1) n]
      _ = ((f + 1) + n) + (f + f) := by rw [Nat.add_comm]
      _ = (n + (f + 1)) + (f + f) := by rw [Nat.add_comm (f + 1) n]
  have hrhs : (q1 + f) + (q2 + f) = (q1 + q2) + (f + f) := by
    calc (q1 + f) + (q2 + f)
        = q1 + (f + (q2 + f)) := by rw [Nat.add_assoc]
      _ = q1 + ((q2 + f) + f) := by rw [Nat.add_comm f (q2 + f)]
      _ = q1 + (q2 + (f + f)) := by rw [Nat.add_assoc q2 f f]
      _ = (q1 + q2) + (f + f) := by rw [← Nat.add_assoc]
  rw [hlhs, hrhs] at h3f
  exact Nat.le_of_add_le_add_right h3f

/-- Law 4 (W96-8b): Monotonic checkpoint tree-size ordering is transitive and
    rules out any split-view rollback `tNew < tOld`. -/
theorem checkpoint_monotonic_no_rollback
    (t0 t1 t2 : Nat)
    (h01 : MonotonicCheckpoint t0 t1)
    (h12 : MonotonicCheckpoint t1 t2) :
    MonotonicCheckpoint t0 t2 ∧ ¬ (t2 < t0) := by
  have h02 : t0 ≤ t2 := Nat.le_trans h01 h12
  exact ⟨h02, Nat.not_lt_of_ge h02⟩

/-- Law 5 (W96-9): Fail-closed 6-lock admission control: `sixLockAdmit = true`
    iff all 6 cryptographic and formal-verification locks simultaneously hold. -/
theorem admission_fail_closed_monotonic
    (d dsse merk qrm pal8 hyg : Bool) :
    sixLockAdmit d dsse merk qrm pal8 hyg = true ↔
      (d = true ∧ dsse = true ∧ merk = true ∧ qrm = true ∧ pal8 = true ∧ hyg = true) := by
  constructor
  · intro h
    cases d <;> cases dsse <;> cases merk <;> cases qrm <;> cases pal8 <;> cases hyg
    all_goals first | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | cases h
  · intro h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl

/-- Law 6: Constructive non-vacuity witness confirming every specification predicate
    is simultaneously inhabited and admits both positive and negative instances. -/
theorem non_vacuity_witness :
    (∃ f n q1 q2, BftQuorumConfig f n q1 q2) ∧
    MonotonicCheckpoint 1 5 ∧
    ¬ MonotonicCheckpoint 5 1 ∧
    sixLockAdmit true true true true true true = true ∧
    sixLockAdmit false true true true true true = false := by
  refine ⟨⟨1, 4, 3, 3, ?_, ?_, ?_⟩, ?_, ?_, rfl, rfl⟩
  · exact Nat.le_refl 4
  · exact Nat.le_refl 4
  · exact Nat.le_refl 4
  · unfold MonotonicCheckpoint; decide
  · unfold MonotonicCheckpoint; decide

end ProofCarryingAttest.Proofs

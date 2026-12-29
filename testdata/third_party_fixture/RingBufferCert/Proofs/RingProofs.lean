/-
  RingBufferCert.Proofs.RingProofs
  Pure-Init machine-checked proofs for bounded SPSC ring buffer safety.
-/

import RingBufferCert.Spec.SecuritySpec

namespace RingBufferCert.Proofs

open RingBufferCert.Spec

theorem init_valid (cap : Nat) (hcap : 0 < cap) :
    ValidRing (initRing cap) := by
  refine ⟨hcap, hcap, hcap, Nat.zero_le cap⟩

theorem push_preserves_valid (s : RingState) (h : ValidRing s) :
    ValidRing (push s) := by
  rcases h with ⟨hcap, hhead, htail, hcount⟩
  unfold push
  by_cases hlt : s.count < s.cap
  · simp only [hlt, ite_true]
    refine ⟨hcap, hhead, Nat.mod_lt _ hcap, hlt⟩
  · simp only [hlt, ite_false]
    exact ⟨hcap, hhead, htail, hcount⟩

theorem pop_preserves_valid (s : RingState) (h : ValidRing s) :
    ValidRing (pop s) := by
  rcases h with ⟨hcap, hhead, htail, hcount⟩
  unfold pop
  by_cases hpos : 0 < s.count
  · simp only [hpos, ite_true]
    refine ⟨hcap, Nat.mod_lt _ hcap, htail, Nat.le_trans (Nat.sub_le s.count 1) hcount⟩
  · simp only [hpos, ite_false]
    exact ⟨hcap, hhead, htail, hcount⟩

theorem push_increments_count (s : RingState) (hlt : s.count < s.cap) :
    (push s).count = s.count + 1 := by
  unfold push
  simp [hlt]

theorem pop_decrements_count (s : RingState) (hpos : 0 < s.count) :
    (pop s).count = s.count - 1 := by
  unfold pop
  simp [hpos]

theorem full_push_unchanged (s : RingState) (hfull : s.count = s.cap) :
    push s = s := by
  unfold push
  have hnot : ¬ (s.count < s.cap) := by omega
  simp [hnot]

theorem empty_pop_unchanged (s : RingState) (hempty : s.count = 0) :
    pop s = s := by
  unfold pop
  have hnot : ¬ (0 < s.count) := by omega
  simp [hnot]

theorem conservation_invariant (s : RingState) (h : ValidRing s) :
    ConservationHolds s := by
  rcases h with ⟨_, _, _, hcount⟩
  unfold ConservationHolds freeSlots
  omega

theorem reset_preserves_valid (s : RingState) (h : ValidRing s) :
    ValidRing (reset s) := by
  rcases h with ⟨hcap, _, _, _⟩
  exact ⟨hcap, hcap, hcap, Nat.zero_le s.cap⟩

end RingBufferCert.Proofs

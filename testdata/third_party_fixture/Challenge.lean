/-
  Challenge.lean — Palomar verification entry point for RingBufferCert.
  Every headline theorem statement references strictly Tier-1 Spec definitions.
-/

import RingBufferCert

open RingBufferCert.Spec

theorem challenge_init_valid (cap : Nat) (hcap : 0 < cap) :
    ValidRing (initRing cap) :=
  RingBufferCert.Proofs.init_valid cap hcap

theorem challenge_push_preserves_valid (s : RingState) (h : ValidRing s) :
    ValidRing (push s) :=
  RingBufferCert.Proofs.push_preserves_valid s h

theorem challenge_pop_preserves_valid (s : RingState) (h : ValidRing s) :
    ValidRing (pop s) :=
  RingBufferCert.Proofs.pop_preserves_valid s h

theorem challenge_push_increments_count (s : RingState) (hlt : s.count < s.cap) :
    (push s).count = s.count + 1 :=
  RingBufferCert.Proofs.push_increments_count s hlt

theorem challenge_pop_decrements_count (s : RingState) (hpos : 0 < s.count) :
    (pop s).count = s.count - 1 :=
  RingBufferCert.Proofs.pop_decrements_count s hpos

theorem challenge_full_push_unchanged (s : RingState) (hfull : s.count = s.cap) :
    push s = s :=
  RingBufferCert.Proofs.full_push_unchanged s hfull

theorem challenge_empty_pop_unchanged (s : RingState) (hempty : s.count = 0) :
    pop s = s :=
  RingBufferCert.Proofs.empty_pop_unchanged s hempty

theorem challenge_conservation_invariant (s : RingState) (h : ValidRing s) :
    ConservationHolds s :=
  RingBufferCert.Proofs.conservation_invariant s h

theorem challenge_reset_preserves_valid (s : RingState) (h : ValidRing s) :
    ValidRing (reset s) :=
  RingBufferCert.Proofs.reset_preserves_valid s h

#print axioms challenge_init_valid
#print axioms challenge_push_preserves_valid
#print axioms challenge_pop_preserves_valid
#print axioms challenge_push_increments_count
#print axioms challenge_pop_decrements_count
#print axioms challenge_full_push_unchanged
#print axioms challenge_empty_pop_unchanged
#print axioms challenge_conservation_invariant
#print axioms challenge_reset_preserves_valid

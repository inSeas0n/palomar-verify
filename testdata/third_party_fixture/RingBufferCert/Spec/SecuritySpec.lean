/-
  RingBufferCert.Spec.SecuritySpec
  Tier-1 Pure-Init specification for a bounded lock-free SPSC ring buffer.
-/

namespace RingBufferCert.Spec

/-- State of a bounded SPSC ring buffer with fixed positive capacity. -/
structure RingState where
  cap : Nat
  head : Nat
  tail : Nat
  count : Nat
  deriving DecidableEq

/-- Structural safety invariant: positive capacity, bounded indices, and bounded occupancy. -/
def ValidRing (s : RingState) : Prop :=
  0 < s.cap ∧ s.head < s.cap ∧ s.tail < s.cap ∧ s.count ≤ s.cap

/-- Number of free slots available for the producer. -/
def freeSlots (s : RingState) : Nat :=
  s.cap - s.count

/-- True iff the ring buffer has reached capacity. -/
def isFull (s : RingState) : Bool :=
  decide (s.count == s.cap)

/-- True iff the ring buffer contains no unread elements. -/
def isEmpty (s : RingState) : Bool :=
  decide (s.count == 0)

/-- Construct an empty ring buffer with capacity `cap`. -/
def initRing (cap : Nat) : RingState :=
  { cap := cap, head := 0, tail := 0, count := 0 }

/-- Producer enqueue transition; rejects writes when full. -/
def push (s : RingState) : RingState :=
  if s.count < s.cap then
    { cap := s.cap
      head := s.head
      tail := (s.tail + 1) % s.cap
      count := s.count + 1 }
  else
    s

/-- Consumer dequeue transition; rejects reads when empty. -/
def pop (s : RingState) : RingState :=
  if 0 < s.count then
    { cap := s.cap
      head := (s.head + 1) % s.cap
      tail := s.tail
      count := s.count - 1 }
  else
    s

/-- Reset ring buffer cursors and occupancy to empty while retaining capacity. -/
def reset (s : RingState) : RingState :=
  { cap := s.cap, head := 0, tail := 0, count := 0 }

/-- Conservation invariant: occupancy plus free slots equals capacity. -/
def ConservationHolds (s : RingState) : Prop :=
  s.count + freeSlots s = s.cap

end RingBufferCert.Spec

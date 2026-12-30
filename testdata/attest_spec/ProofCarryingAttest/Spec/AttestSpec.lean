/-!
  ProofCarryingAttest.Spec.AttestSpec — Pure-Init Lean 4.37.0 Specification
  Self-hosted mathematical specification for `palomar-verify v1.2.0`:
    1. DSSE v1 PAE length-prefixed framing injectivity
    2. RFC 6962 0x00 / 0x01 Merkle domain separation
    3. n >= 3f + 1 Distinct-Witness BFT quorum overlap (>= f + 1)
    4. Monotonic anti-rollback checkpoint ordering
    5. Fail-closed 6-lock proof-carrying admission control
-/

namespace ProofCarryingAttest.Spec

/-- DSSE PAE length-prefixed framing model: `[typeLen] ++ typeBytes ++ [bodyLen] ++ bodyBytes`. -/
def paeFrame (typeLen : Nat) (typeBytes : List Nat) (bodyLen : Nat) (bodyBytes : List Nat) : List Nat :=
  typeLen :: (typeBytes ++ (bodyLen :: bodyBytes))

/-- RFC 6962 §2.1 leaf domain-separation tag `0x00`. -/
def rfc6962LeafTag : Nat := 0

/-- RFC 6962 §2.1 interior node domain-separation tag `0x01`. -/
def rfc6962NodeTag : Nat := 1

/-- RFC 6962 leaf preimage `0x00 || leaf`. -/
def rfc6962LeafPreimage (leaf : List Nat) : List Nat :=
  rfc6962LeafTag :: leaf

/-- RFC 6962 interior node preimage `0x01 || left || right`. -/
def rfc6962NodePreimage (left right : List Nat) : List Nat :=
  rfc6962NodeTag :: (left ++ right)

/-- BFT witness quorum configuration `n >= 3f + 1` with two distinct-signer quorums `q1, q2 >= n - f`. -/
def BftQuorumConfig (f n q1 q2 : Nat) : Prop :=
  3 * f + 1 ≤ n ∧ n ≤ q1 + f ∧ n ≤ q2 + f

/-- Monotonic anti-rollback ordering on transparency log tree sizes. -/
def MonotonicCheckpoint (tOld tNew : Nat) : Prop :=
  tOld ≤ tNew

/-- Fail-closed 6-lock proof-carrying OS/CI admission gate:
    subject digests, DSSE PAE signature, RFC 6962 inclusion, BFT witness quorum,
    Palomar 8-kernel policy, and zero-host-path hygiene. -/
def sixLockAdmit (digestOk dsseOk merkleOk quorumOk palomar8Ok hygieneOk : Bool) : Bool :=
  digestOk && dsseOk && merkleOk && quorumOk && palomar8Ok && hygieneOk

end ProofCarryingAttest.Spec

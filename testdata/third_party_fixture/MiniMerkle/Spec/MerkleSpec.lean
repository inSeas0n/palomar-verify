/-
  MiniMerkle.Spec.MerkleSpec
  Independent Pure-Init Lean 4.37.0 specification for RFC 6962 (0x00 / 0x01)
  domain-separated Merkle tree tags, inclusion claims, and audit-path evaluation.
-/

namespace MiniMerkle.Spec

/-- RFC 6962 Section 2.1 leaf domain separation tag (`0x00`). -/
def leafDomainTag : Nat := 0

/-- RFC 6962 Section 2.1 interior node domain separation tag (`0x01`). -/
def nodeDomainTag : Nat := 1

/-- Domain-tagged preimage separating leaves (`0x00`) from internal nodes (`0x01`). -/
structure TaggedPreimage where
  domainTag : Nat
  payload : List Nat
  deriving DecidableEq

/-- One step along a Merkle audit path from leaf to root. -/
structure AuditStep where
  isRight : Bool
  siblingDigest : Nat
  deriving DecidableEq

/-- Structural inclusion claim for a leaf inside a Merkle tree of size `treeSize`. -/
structure InclusionClaim where
  leafIndex : Nat
  treeSize : Nat
  proofDepth : Nat
  deriving DecidableEq

/-- Encode an RFC 6962 `0x00` leaf preimage. -/
def encodeLeafPreimage (data : List Nat) : TaggedPreimage :=
  { domainTag := leafDomainTag, payload := data }

/-- Encode an RFC 6962 `0x01` interior-node preimage. -/
def encodeNodePreimage (left right : Nat) : TaggedPreimage :=
  { domainTag := nodeDomainTag, payload := [left, right] }

/-- Predicate holding iff `tag` is the RFC 6962 leaf tag (`0x00`). -/
def IsLeafTag (tag : Nat) : Prop :=
  tag = 0

/-- Predicate holding iff `tag` is the RFC 6962 node tag (`0x01`). -/
def IsNodeTag (tag : Nat) : Prop :=
  tag = 1

/-- Predicate holding iff `tag` is a valid RFC 6962 domain separation tag (`0x00` or `0x01`). -/
def ValidDomainTag (tag : Nat) : Prop :=
  tag = 0 ∨ tag = 1

/-- Predicate holding iff a leaf index lies strictly within a non-empty Merkle tree. -/
def ValidInclusionBounds (leafIndex treeSize : Nat) : Prop :=
  0 < treeSize ∧ leafIndex < treeSize

/-- Structural validity invariant for an inclusion claim. -/
def ValidClaim (c : InclusionClaim) : Prop :=
  0 < c.treeSize ∧ c.leafIndex < c.treeSize ∧ c.proofDepth ≤ c.treeSize

/-- Deterministic modular digest combiner for `0x00` leaf payloads. -/
def leafDigest (val : Nat) : Nat :=
  (val * 31 + leafDomainTag) % 65521

/-- Deterministic modular digest combiner for `0x01` interior nodes. -/
def combineDigest (left right : Nat) : Nat :=
  (left * 131 + right * 17 + nodeDomainTag) % 65521

/-- Advance a running digest across a single Merkle audit step. -/
def stepDigest (cur : Nat) (s : AuditStep) : Nat :=
  if s.isRight then combineDigest cur s.siblingDigest else combineDigest s.siblingDigest cur

/-- Fold a Merkle audit path from leaf digest up to the candidate root. -/
def evalAuditPath (cur : Nat) : List AuditStep → Nat
  | [] => cur
  | s :: rest => evalAuditPath (stepDigest cur s) rest

/-- Boolean verifier returning `true` iff `path` reproduces `expectedRoot` from `leafVal`. -/
def verifyInclusion (leafVal expectedRoot : Nat) (path : List AuditStep) : Bool :=
  decide (evalAuditPath (leafDigest leafVal) path == expectedRoot)

/-- Append a new leaf to a tree, preserving an existing leaf's index and proof depth. -/
def appendLeaf (c : InclusionClaim) : InclusionClaim :=
  { leafIndex := c.leafIndex, treeSize := c.treeSize + 1, proofDepth := c.proofDepth }

end MiniMerkle.Spec

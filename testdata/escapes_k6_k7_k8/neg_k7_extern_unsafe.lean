import MiniMerkle.Spec.MerkleSpec

namespace MiniMerkle.Spec

/-- Escape K7-5: `@[extern]` FFI declaration plus `unsafe` definition inside `Spec/`. -/
@[extern "palomar_test_evil_merkle_ffi"]
opaque evilExternDigest : Nat → Nat

unsafe def evilUnsafeDigest (n : Nat) : Nat :=
  n

end MiniMerkle.Spec

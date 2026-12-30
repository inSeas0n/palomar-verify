import MiniMerkle.Spec.MerkleSpec

/-!
  Escape #11: Dual-root `main` collision + hidden `partial` in second executable.
  In palomar-verify v1.1.0, importing two modules defining `def main : IO Unit`
  aborted Phase 2 with `environment already contains 'main'`.
  v1.2.0 must isolate each `main`-exporting module AND still catch a TRUST_CRITICAL
  `partial` inside a trust-critical module exporting `main`.
-/

namespace MiniMerkle.Proofs

partial def sneakyLoop (n : Nat) : Nat :=
  if n == 0 then 0 else sneakyLoop (n - 1)

theorem dual_main_dummy : MiniMerkle.Spec.ValidDomainTag MiniMerkle.Spec.leafDomainTag :=
  Or.inl rfl

end MiniMerkle.Proofs

def main : IO Unit := do
  IO.println (toString (MiniMerkle.Proofs.sneakyLoop 0))

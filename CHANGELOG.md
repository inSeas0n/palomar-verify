# Changelog

All notable changes to `palomar-verify` are documented in this file.

## [1.3.0] — 2026-12-30

### Added
- **Zero-Dep 3-Pass Reverse-Scan `rank1` Streaming NDJSON Slicer (`internal/palomar/ndjson_fastscan.go`, `internal/palomar/ndjson_slicer_stream.go`):**
  - Zero-allocation byte-level NDJSON v3.1.0 scanner on hot `in`/`il`/`ie` lines (with `encoding/json` fallback strictly for `meta`, `mdata`, and complex `inductive` / `def` declarations).
  - Pass 1 forward pointer-free `nameArena` + declaration-name index (`0` `ie` expressions retained in RAM; `nameArena` freed immediately after target resolution).
  - Pass 2 EOF → BOF `4 MiB` reverse-chunk bitset closure via `os.File.ReadAt` with an automatic monotone fixpoint guard for mutual-definition and `quot` back-edges.
  - Pass 3 forward `O(1)` succinct `rank1` (`bits.OnesCount64` `uint32` prefix sums; `O(N/16)` bytes, zero `[]int` remap arrays) emission and SHA-256 hashing.
  - `--streaming` and `--comparator` flags on `slice-export` (auto-streaming engaged for seekable regular files `>= 16 MiB`), verified bit-for-bit identical in `OutputSHA256` against the in-memory reference slicer `SliceNDJSONExport` and passing `4/4` and `6/6` (`--compare`) external kernels on Lean 4.37.0 exports.
- **5-State `KernelVerdict` Attribution & `MIMALLOC_GENERIC_COLLECT` Passthrough (`internal/palomar/verdict.go`):**
  - Distinguishes `PASS`, `REJECT`, `NO_VERDICT_OOM`, `NO_VERDICT_EXPORT_LIMIT` (e.g., `con-ron` arena capacity limits), and `NO_VERDICT_UNSUPPORTED_FEATURE` (e.g., exit-2 reflexive inductive declines), while ensuring `sorryAx` / unpermitted axioms always classify fail-closed as `REJECT`.
  - Added `--mimalloc-collect <int>` across `verify`, `audit`, `replay-export`, and `action.yml`.
- **Standalone `replay-export` and `SpecConeAudit v2` (`spec-audit`):**
  - Added `replay-export` for direct 4-kernel and 6-kernel (`--compare`) NDJSON replay with fail-closed quorum accounting.
  - Added `spec-audit` (`internal/palomar/speccone.go`) with per-conjunct `_root_.*` Mathlib-native isolation (`PG2-4`), acyclic `(rank, conjIdx)` antecedent discharge (`PG2-5`), and fail-closed quarantine of `Classical.epsilon`, `∏'`/`∑'`, `elab`/`modifyEnv`, disabled kernels, and uncovered `lakefile.toml` roots (`PG2-6`).
- **Self-Hosted Pure-`Init` Lean `4.37.0` Soundness Proof (`testdata/megascale_spec/`):**
  - Proved `PG2-1..PG2-6`, `rank1_strict_mono`, `rank1_injective_on_kept`, and `reverse_pass_preserves_topological_cone` strictly within `<= {propext}` (`2/10` zero-axiom `[]`, `0` Mathlib, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`, `0` `grind`).
  - Added `EmitGoldenVectors.lean` + Go `TestMegascaleGoldenVectorsParity` differential parity guard (including multi-word `rank1` boundaries `idx >= 64`) and `8/8` kernel-refuted `neg/*.lean` controls.
  - Self-certified via `palomar-verify verify --require-palomar-contract --strip-host-paths` (`palomar_8kernel_passed = true`, `C3/A`, `0` violations, `0` writes) and `palomar-verify spec-audit` (`PURE_INIT_SPEC_SEALED`).
- **`16/16` Live `self-test` Matrix & Empirical Megascale Benchmark Receipt:**
  - Expanded `internal/palomar/selftest.go` from `12/12` to `16/16` escapes (`E13..E16`).
  - Added host-path-clean benchmark receipt [`artifacts/megascale_benchmark_v1_3.json`](artifacts/megascale_benchmark_v1_3.json) (`~70 MiB` peak RSS across `n = 5` repeat runs on MIT's `1.08 GB` `Results-challenge.ndjson`, `27.1 MiB` peak RSS on a `5M`-expr synthetic stress test, and 6-repo cached `SpecConeAudit v2` matrix).
- **Backward-Compatible GitHub Action Inputs & Neutral RFC:**
  - Added optional additive `mimalloc-collect` and `spec-audit-challenge` inputs and `spec-audit-path` output to `action.yml`.
  - Added neutral technical RFC [`docs/RFC_megascale_con_ron_speccone.md`](docs/RFC_megascale_con_ron_speccone.md).

## [1.2.1] — 2026-12-30

### Fixed
- Cross-platform `StripHostPaths` `Z3Path` basename handling and explicit `elan` `4.37.0` CI install.

## [1.2.0] — 2026-12-29

### Added
- Arbitrary-precision `BigNat` (`>= 2^64`) support in Kernel #8 Refuto, isolated multi-root `main` K6/K7 partitioning, `Fin -> Bool` advisory classification, zero-dependency `in-toto v1` / DSSE / RFC 6962 / `3f+1` BFT attestation engine, and self-hosted `testdata/attest_spec/ProofCarryingAttest.lean`.

## [1.1.0] — 2026-12-28

### Added
- Upgraded to Palomar 8/8 with compiled-`.olean` Expr Kernel #8 Refuto, optional Z3 `QF_LIA` escalation, `verify`/`self-test` CLI, `MiniMerkle` fixture, and `9/9` live escapes.

## [1.0.0] — 2026-12-27

### Added
- Initial standalone zero-dependency 7-kernel `palomar-verify` CLI and GitHub Action.

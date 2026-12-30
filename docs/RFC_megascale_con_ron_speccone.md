# Technical Note & RFC: 5-State Kernel Verdicts, `MIMALLOC_GENERIC_COLLECT`, Bounded-RAM `rank1` NDJSON Cone Slicing, and `SpecConeAudit v2`

**Version:** `palomar-verify v1.3.0` · **Date:** `2026-12-30` · **Status:** Informational Technical Specification (Verified Local Implementation & Receipts)
**Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; ORCID `https://orcid.org/0009-0007-1081-324X`; `https://jordanendres.com`; GitHub `@inSeas0n`) with AI engineering assistance from `Gemini 4 Neon xHigh`.
**Non-Affiliation & Epistemic Scope:** Independent personal research. Not affiliated with, endorsed by, sponsored by, or officially connected to MIT, Andrew V. Sutherland, the authors of `constantterm/gln`, OpenAI, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. This note addresses verification tooling and export-slicing engineering only and makes zero claims regarding the ultimate mathematical validity of any external formalization.

---

## 1. Motivation: Megascale Lean 4 Export Verification Bottlenecks

Large Mathlib-scale `lean4export` v3.1.0 NDJSON exports (from `1 GB` challenge exports up to `~100 GB` / `1.7B`-line solution exports) expose four distinct engineering bottlenecks in multi-kernel Lean 4 verification pipelines:

1. **Conflation of Capacity Declines with Soundness Rejections:** When an independent checker exits non-zero due to an internal arena capacity limit (e.g., `con-ron` exit-2 `"declined: arena: expr constructor at capacity"`), an OOM kill (`exit 137`), or an unsupported reflexive inductive feature (exit-2 `"declined: in-process model ...: reflexive member"`), binary pass/fail tooling conflates resource/feature declines with mathematical type errors (`REJECT`).
2. **Allocator Overhead on Multi-GB Replays:** External checkers linked with `mimalloc` can spend substantial time in eager collection cycles on multi-GB exports unless `MIMALLOC_GENERIC_COLLECT` (e.g., `1000000`) is forwarded cleanly.
3. **Monolithic Export Memory Walls During Per-Theorem Splitting:** Loading all `ie` expression nodes into an in-memory graph to slice a single theorem's dependency cone exceeds workstation RAM on multi-hundred-million-expression exports (`>100 GB` heap at `1.5B` expressions).
4. **Specification TCB Opacity:** Large challenge files can mix unconditional Mathlib-native conjuncts (`_root_.RiemannHypothesis`), cross-theorem existential discharges, and specification traps (`Classical.epsilon`, `∏'`/`∑'`, `elab`/`modifyEnv`, disabled kernels, or uncovered `lakefile.toml` roots) inside a single file.

---

## 2. Protocol Summary & Machine-Checked Laws (`PG2-1` – `PG2-6`)

All six invariants are formalized in Pure-`Init` Lean `4.37.0` (`testdata/megascale_spec/`, `0` Mathlib, `<= {propext}`, `0` `Classical.choice`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`, `0` `grind`), verified bit-exact against Go via `EmitGoldenVectors.lean` (`TestMegascaleGoldenVectorsParity`), and paired with `8/8` kernel-refuted negative controls (`testdata/megascale_spec/neg/*.lean`):

### 2.1 Five-State `KernelVerdict` & Fail-Closed Quorum (`PG2-1`, `PG2-2`)
Every kernel invocation maps deterministically to one of five disjoint states:
- `PASS`: exit code `0` within configured export byte caps.
- `NO_VERDICT_EXPORT_LIMIT`: export byte-budget overflow or kernel arena-capacity decline.
- `NO_VERDICT_OOM`: out-of-memory / `exit 137` / allocation abort.
- `NO_VERDICT_UNSUPPORTED_FEATURE`: exit-2 feature decline (e.g., reflexive inductive member).
- `REJECT`: fail-closed default for mathematical type errors, `sorryAx`, or unpermitted axioms (even when reported with exit code `2` and `"declined:"`).

A multi-kernel quorum seals (`sealed = true`) **if and only if** `required > 0`, `passed >= required`, and `rejected = oom = export_limit = unsupported = 0`. A `NO_VERDICT_*` decline therefore never seals a quorum and never falsely reports a soundness `REJECT`.

### 2.2 `MIMALLOC_GENERIC_COLLECT` Passthrough
`verify`, `audit`, `replay-export`, and `action.yml` accept `--mimalloc-collect <int>` (e.g., `1000000`), injecting `MIMALLOC_GENERIC_COLLECT=<int>` into external kernel subprocess environments without modifying repository state.

### 2.3 Bounded-RAM 3-Pass Reverse-Scan Succinct `rank1` NDJSON Slicer (`PG2-3`)
To slice per-theorem self-contained dependency cones from gigabyte-to-100 GB-scale `lean4export` v3.1.0 files with zero external Go dependencies and zero temporary edge files:

1. **Pass 1 (Forward Index — `0` `ie` in RAM):** Zero-alloc byte scanner (`ndjson_fastscan.go`) indexes only `in` Name segments into a pointer-free byte arena (`nameArena`), records `isDeclName` bitset + `quot` names + ID bounds/monotonicity, resolves `--target` / `--comparator` names plus `Nat`/`String` literal backing declarations, and immediately releases `nameArena`.
2. **Pass 2 (Reverse EOF → BOF `4 MiB` Chunked Closure):** Reads backward via `os.File.ReadAt`, updating compact `[]uint64` bitsets (`keepDeclName`, `keepIe`, `keepIl`, `keepIn`). On strictly topological exports, closure completes in one reverse pass (`reverse_pass_preserves_topological_cone`); a monotone fixpoint guard detects late back-edges (`declSeen` / monotonic ID thresholds for mutual definitions and `quot` packages) and repeats Pass 2 cleanly until `lateBackEdges == 0` (capped at `8` sweeps fail-closed).
3. **Pass 3 (Forward `O(1)` Succinct `rank1` Emission):** Builds cumulative `uint32` `bits.OnesCount64` prefix sums (`Rank1Index`, `O(N/16)` bytes, zero `[]int` remap arrays):
   $$\mathrm{rank}_1(i) = \mathrm{prefix}[\lfloor i/64 \rfloor] + \mathrm{popcount}(\mathrm{words}[\lfloor i/64 \rfloor] \mathbin{\&} ((1 \ll (i \bmod 64)) - 1))$$
   Proven strictly monotone and injective on kept IDs (`rank1_strict_mono`, `rank1_injective_on_kept`), enforcing `--max-expr-budget` before emission (`EXCEEDS_CON_RON_ARENA_BUDGET`) and achieving bit-for-bit identical `OutputSHA256` against the in-memory reference slicer `SliceNDJSONExport`.

### 2.4 `SpecConeAudit v2` (`PG2-4`, `PG2-5`, `PG2-6`)
`palomar-verify spec-audit` deterministically evaluates `Challenge.lean` alongside optional `comparator.json` and `lakefile.toml`:
- **Per-Conjunct Mathlib Isolation (`PG2-4`):** Separates unshadowed, unguarded `_root_.*` conjuncts (`MATHLIB_NATIVE_UNCONDITIONAL`) even while the enclosing file stays quarantined.
- **Acyclic Antecedent Discharge (`PG2-5`):** Discharges universally guarded antecedent predicates only against strictly earlier `(theorem_rank, conjunct_idx)` existential witnesses (`acyclic_discharge_prevents_self_cycle`).
- **Fail-Closed Trap Quarantine (`PG2-6`):** Any non-zero `Classical.epsilon`, `∏'`/`∑'`, `elab`/`modifyEnv`, disabled paranoid kernel, or uncovered `lakefile.toml` root forces `admitted_to_pure_core = false`.

---

## 3. Verified Empirical Receipts (`artifacts/megascale_benchmark_v1_3.json`)

All runs executed locally with `CGO_ENABLED=0`, `CUDA_VISIBLE_DEVICES=-1`, Ollama `size_vram == 0`, and `n = 5` repeats per cone:

1. **MIT `Results-challenge.ndjson` (`1,081,293,505` bytes, `19,009,484` exprs, `sha256: 8877c7ea795aab5a...`):**
   - `Results.riemann_hypothesis_standard_and_pairs`: `6.00 s` median, `71.99 MiB` peak RSS, `7,976,690` exprs (`58.04%` pruned), `sha256: a3458554be386b41...` (`5/5` identical).
   - `Results.p_curvature_theorem`: `5.59 s` median, `70.57 MiB` peak RSS, `3,821,368` exprs (`79.90%` pruned), `sha256: 0e3185a19b0a0c29...` (`5/5` identical). Live `215 MB` 4-kernel replay with `--mimalloc-collect 1000000`: `leanchecker-paranoid` `PASS` (`exit 0`); `con-leche` (`1.36 s` check), `con-ron` (`2.44 s`, `0` arena overflow), and `nanoda_bin` parsed and checked all `29,032` prior declarations cleanly and failed closed (`REJECT`) strictly on the challenge file's `sorryAx`.
   - `Results.words`: `9.02 s` median, `69.38 MiB` peak RSS, `12,551,464` exprs (`33.97%` pruned), `sha256: c4ec46118e8fac33...` (`5/5` identical).
   - Surrogate-to-anchor Pearson correlation (`output_bytes` vs. true `rank1` `sliced_exprs`): `r = 0.99994`.
2. **Synthetic `5,000,000`-Expr Stress Test (`217.8 MB`):**
   - `0.752 s` median (`n = 5`), `27.10 MiB` peak RSS (budget `< 512 MiB`), exact `100,000 / 5,000,000` exprs (`98.0%` pruned).
3. **Sorry-Free Lean `4.37.0` `MegascaleVerify` Streaming Slice & `6/6` Replay (`--compare`):**
   - Sliced `challenge_reverse_pass_preserves_topological_cone` (`11,847 / 15,809` exprs, `sha256: ba4a784af7187180...`); `6/6` kernels passed in `97.63 ms` (`leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`, `con-leche --compare`, `con-ron --compare`, `sealed = true`).
4. **6-Repo Cached `SpecConeAudit v2` Matrix:**
   - `constantterm/gln` (`37,779` LOC, `4,483` defs / `448` thms, `55` `Classical.epsilon`, `1` `elab`, `nanoda` disabled): `DERIVATION_PARTIAL_SPEC_UNAUDITED` (`admitted_to_pure_core = false`, `1` Mathlib conjunct isolated, `1` antecedent discharged, `sha256: 3553b26d698757a0...`).
   - `openai/math (StrongBSD)` (`179` LOC, `16` defs / `1` thm, `1` `tsum`): `SPEC_AUDIT_REQUIRED` (`admitted_to_pure_core = false`, `sha256: 7429b35f12f4b8ab...`).
   - `lsernau/grh-lean` (`20` LOC, `0` defs / `5` thms): `PURE_INIT_SPEC_SEALED` (`admitted_to_pure_core = true`, `sha256: a46f5555dfbf4905...`).
   - `anthropics/fermats-last-theorem` (`128` LOC, Mathlib import, `0` defs / `1` thm): `CLASSICAL_COMPACT_SPEC` (`admitted_to_pure_core = false`, `sha256: 54f4b0c3e3f7fd32...`).
   - `google-deepmind/formal-papers (Korselt)` (`750` LOC, `0` defs / `48` thms): `PURE_INIT_SPEC_SEALED` (`admitted_to_pure_core = true`, `sha256: c06eaef6dea4fce2...`).
   - `inSeas0n/palomar-verify (testdata/megascale_spec)` (`103` LOC, `0` defs / `10` thms, `1` antecedent discharged): `PURE_INIT_SPEC_SEALED` (`admitted_to_pure_core = true`, `sha256: d1812b63f467c4f1...`).

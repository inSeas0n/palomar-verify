<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="palomar-verify v1.3.0: Standalone Zero-Dependency 8-Kernel Lean 4 Formal Verification Auditor, Megascale Streaming NDJSON Cone Slicer & Proof-Carrying Attestation Engine" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# palomar-verify (`v1.3.0`)

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25817798.svg)](https://doi.org/10.5281/zenodo.25817798) [![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Go 1.24](https://img.shields.io/badge/Go-1.24%20Zero%20Deps-00ADD8.svg)](go.mod) [![Palomar 8-Kernel](https://img.shields.io/badge/Palomar-8%20Kernels-0D7A44.svg)](#8-kernel-verification-matrix--5-state-verdicts) [![NDJSON Slicer](https://img.shields.io/badge/NDJSON%20Slicer-Rank1%20Streaming-1D4ED8.svg)](#megascale-3-pass-reverse-scan-rank1-ndjson-slicer) [![in-toto v1 DSSE](https://img.shields.io/badge/Attestation-in--toto%20v1%20DSSE-6D28D9.svg)](#proof-carrying-attestation--self-hosted-proofs)

**Standalone, zero-dependency Go 1.24 CLI and reusable GitHub Action auditing Lean 4 repositories across all 8 Palomar kernels (K1..K5 with 5-state verdicts and `MIMALLOC_GENERIC_COLLECT`, K6 `#trusted_closure`, K7 `QED_LEAF`, compiled-`.olean` K8 `Refuto` + `BigNat` + Z3 `QF_LIA`), slicing gigabyte-to-100 GB-scale `lean4export` v3.1.0 NDJSON cones in bounded RAM (`slice-export --streaming`), running `SpecConeAudit v2` (`spec-audit`), and issuing `in-toto v1` DSSE Ed25519 + RFC 6962 + `3f+1` BFT attestations.**

## 60-Second GitHub Action Adoption

```yaml
- name: Palomar Verify (8-Kernel Lean 4 Auditor & Attester)
  id: palomar
  uses: inSeas0n/palomar-verify@v1
  with:
    repo-path: "."
    mode: "lean-k167"            # use "full8" when external NDJSON kernels are installed
    z3: "auto"                   # auto | off | require (QF_LIA escalation for K8)
    check-contract: "true"
    mimalloc-collect: "1000000"  # optional: MIMALLOC_GENERIC_COLLECT for large replays
    spec-audit-challenge: ""     # optional: Challenge.lean path for SpecConeAudit v2
    attest: "true"               # optional: emit signed in-toto v1 DSSE + RFC 6962 bundle
```

Exports `ok`, `verdict`, `trust-profile`, `kernel8_status`, `palomar8_passed`, `report-path`, `spec-audit-path`, and `attestation-path` to `$GITHUB_OUTPUT` and `$GITHUB_STEP_SUMMARY`.

## CLI Usage

```bash
CGO_ENABLED=0 go build -trimpath -o palomar-verify ./cmd/palomar-verify

# 8-kernel audit with Palomar contract, Z3 QF_LIA & mimalloc tuning
./palomar-verify verify --repo ./my-lean-repo --kernels all --require-palomar-contract \
  --z3 auto --mimalloc-collect 1000000 --pretty --strip-host-paths

# Bounded-RAM 3-pass reverse-scan rank1 NDJSON v3.1.0 cone slicing (auto-streaming >= 16 MiB)
./palomar-verify slice-export --streaming --in Results-challenge.ndjson \
  --target Results.p_curvature_theorem --out cone.ndjson --max-expr-budget 50000000 --pretty

# Standalone 4/6-kernel NDJSON replay & SpecConeAudit v2
./palomar-verify replay-export --solution-export cone.ndjson --mimalloc-collect 1000000 --pretty --strip-host-paths
./palomar-verify spec-audit --challenge Challenge.lean --comparator comparator.json --lakefile lakefile.toml --pretty

# Zero-dep Ed25519 attestation & 6-lock offline OS/CI admission (keygen / attest / verify-attestation)
./palomar-verify self-test --pretty --strip-host-paths   # MiniMerkle 8/8 + 16/16 live escapes
```

Exit codes: `0` (`PASS` / `ADMIT`), `1` (`FAIL` / `DENY`), `2` (`CLI_OR_ENV_ERROR`). Every audit verifies `zero_writes: true` via pre/post tree fingerprinting.

## 8-Kernel Verification Matrix & 5-State Verdicts

| Kernel | Scope | Fail-Closed Contract |
| :--- | :--- | :--- |
| **K1** | Lean 4 (`Challenge.lean` / `Axioms.lean`) | Read-only `lean` check (no `-o`); blocks `sorryAx`, `ofReduceBool`, `trustCompiler`. |
| **K2–K5** | `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron` | Chunked (`<= 22 KiB`) NDJSON replay with `MIMALLOC_GENERIC_COLLECT` and 5-state `KernelVerdict` (`PASS`, `REJECT`, `NO_VERDICT_OOM`, `NO_VERDICT_EXPORT_LIMIT`, `NO_VERDICT_UNSUPPORTED_FEATURE`). |
| **K6** | `#trusted_closure` (`.olean`) | Provenance check (`env.getModuleIdxFor?`) catching `Proofs.*`/`BugInjection.*` statement smuggling + lexical K-hygiene (`arXiv:2612.19369`). |
| **K7** | `QED_LEAF` (`arXiv:2612.17783`) | Phase-1 zero-import passive `.olean` initializer block -> Phase-2 isolated multi-root `main` audit (`implemented_by`, `extern`, `unsafe`, `partial`, axioms). |
| **K8 / K8B** | `Refuto` (`arXiv:2612.29792`) & `SpecConeAudit v2` | Compiled-`.olean` `BigNat` vacuity/Padoa audit + Z3 `QF_LIA`; `spec-audit` isolates `_root_.*` Mathlib conjuncts, tracks acyclic `(rank, conjIdx)` discharges, and quarantines `Classical.epsilon`, `∏'`/`∑'`, `elab`/`modifyEnv`, disabled kernels, and uncovered `lakefile` roots. |

## Megascale 3-Pass Reverse-Scan `rank1` NDJSON Slicer

`internal/palomar/ndjson_fastscan.go` + `ndjson_slicer_stream.go` slice `lean4export` v3.1.0 files in bounded RAM (bit-for-bit identical `OutputSHA256` to in-memory `SliceNDJSONExport`, zero temp edge files): Pass 1 indexes `in` names in a pointer-free `nameArena` (`0` `ie` in RAM, freed pre-Pass 2); Pass 2 runs EOF → BOF `4 MiB` reverse-chunk bitset closure with a monotone fixpoint guard; Pass 3 emits with `O(1)` succinct `rank1` (`bits.OnesCount64` `uint32` prefix sums).

### Live `1.08 GB` MIT Challenge & `5M`-Expr Stress Benchmarks (`n = 5` Runs)

Measured locally (`CGO_ENABLED=0`, `CUDA_VISIBLE_DEVICES=-1`, Ollama `size_vram == 0`) on MIT's SHA-256-verified `1.08 GB` `Results-challenge.ndjson` (`19,009,484` exprs, `114,378` decls, `sha256: 8877c7ea795aab5a...`). Full receipt: [`artifacts/megascale_benchmark_v1_3.json`](artifacts/megascale_benchmark_v1_3.json); technical design: [`docs/RFC_megascale_con_ron_speccone.md`](docs/RFC_megascale_con_ron_speccone.md).

| Target / Stress Benchmark | Runs | Median Wall | Peak RSS | Exprs Kept / Total | Reduction | `OutputSHA256` (Prefix) |
| :--- | :-: | :-: | :-: | :-: | :-: | :--- |
| `Results.riemann_hypothesis_standard_and_pairs` | 5 | `6.00 s` | `71.99 MiB` | `7,976,690 / 19,009,484` | `58.04%` | `a3458554be386b41` (`5/5`) |
| `Results.p_curvature_theorem` | 5 | `5.59 s` | `70.57 MiB` | `3,821,368 / 19,009,484` | `79.90%` | `0e3185a19b0a0c29` (`5/5`) |
| `Results.words` | 5 | `9.02 s` | `69.38 MiB` | `12,551,464 / 19,009,484` | `33.97%` | `c4ec46118e8fac33` (`5/5`) |
| Synthetic `5M`-Expr Stress (`217.8 MB`) | 5 | `0.75 s` | `27.10 MiB` | `100,000 / 5,000,000` | `98.00%` | `a093dfc2f0af6d7a` (`5/5`) |

- **MIT Cone Stats:** Unweighted mean `6.87 s`, `70.65 MiB` peak RSS (`r = 0.99994` bytes vs. `rank1` exprs). On the sliced `215 MB` `Results.p_curvature_theorem` cone (`--mimalloc-collect 1000000`), `leanchecker-paranoid` passes (`exit 0`) while `con-leche` (`1.36 s`), `con-ron` (`2.44 s`, `0` arena overflow), and `nanoda_bin` check cleanly up to the challenge file's intentional `sorryAx` (`REJECT`).
- **Sorry-Free `6/6` Replay:** On `testdata/megascale_spec` (`11,847 / 15,809` exprs), all `6/6` kernels pass in `97.63 ms` (`leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron`, `con-leche --compare`, `con-ron --compare`).

## Proof-Carrying Attestation & Self-Hosted Proofs

- **`testdata/megascale_spec/` (`v1.3.0`, `C3/A`, `8/8` PASS, `PURE_INIT_SPEC_SEALED`):** Pure-`Init` Lean `4.37.0` (`<= {propext}`, `0` Mathlib, `0` `Classical.choice`/`Quot.sound`/`sorryAx`) proving `PG2-1..PG2-6`, `rank1_strict_mono`, and `reverse_pass_preserves_topological_cone`, paired with `EmitGoldenVectors.lean` (`TestMegascaleGoldenVectorsParity`) and `8/8` kernel-refuted `neg/*.lean` controls.
- **`testdata/attest_spec/` (`v1.2.0`):** Pure-`Init` Lean `4.37.0` proof (`5/6` `[]`, `1/6` `[propext]`) certifying zero-dep `in-toto v1` DSSE Ed25519 PAE, RFC 6962 `0x00`/`0x01` Merkle proofs, `n >= 3f + 1` distinct-witness BFT overlap, anti-rollback, and 6-lock admission.
- **`self-test` (`16/16` Caught):** `MiniMerkle` (`8/8`) + `12` K6/K7/K8/`BigNat`/dual-`main`/attestation escapes + `E13` (`con-ron` arena decline), `E14` (streaming budget/completeness/parity), `E15` (`SpecCone` `epsilon`/`elab`/`nanoda` quarantine + `_root_.RiemannHypothesis` isolation + `LLC` discharge), `E16` (uncovered `lakefile` roots).

## Build, References & Attribution

```bash
CGO_ENABLED=0 go vet ./... && CGO_ENABLED=0 go test -count=1 ./... && CGO_ENABLED=0 go build -trimpath -o palomar-verify ./cmd/palomar-verify
```

References: Lean 4 (CADE 28, DOI `10.1007/978-3-030-79876-5_37`), Palomar (`arXiv:2611.21749`), `QED_LEAF` (`arXiv:2612.17783`), Checking Classes (`arXiv:2612.19369`), `Refuto` (`arXiv:2612.29792`), RFC 6962.

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); `@inSeas0n`; HF `@jdendres93`).
- **AI Assistance:** Directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all proofs, tests, `16/16` escapes, Z3 checks, and benchmarks were machine-checked. **License:** MIT (`LICENSE`).

> **Disclaimer:** Independent personal research by Jordan D. Endres; not affiliated with, endorsed by, sponsored by, or officially connected to MIT, Andrew V. Sutherland, `constantterm/gln`, OpenAI, Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Benchmarks verify engineering mechanics only and make zero claims regarding the mathematical validity of external formalizations.

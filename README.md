<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="palomar-verify v1.0.0: Standalone Zero-Dependency 7-Kernel Lean 4 Formal Verification Auditor" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# palomar-verify (`v1.0.0`)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Go 1.24](https://img.shields.io/badge/Go-1.24%20Zero%20Deps-00ADD8.svg)](go.mod) [![Palomar 7-Kernel](https://img.shields.io/badge/Palomar-7%20Kernels-0D7A44.svg)](#7-kernel-verification-matrix)

**Standalone, zero-dependency Go CLI and reusable GitHub Action auditing Lean 4 repositories across all 7 Palomar verification kernels (K1..K5 multi-kernel replay, K6 `#trusted_closure`, K7 `QED_LEAF`) and Palomar contract manifests with strict zero-writes guarantees.**

## 60-Second GitHub Action Adoption

Drop `palomar-verify` into any Lean 4 workflow after `lake build`:

```yaml
- name: Palomar Verify (Lean 4 K1 + K6 + K7)
  id: palomar
  uses: inSeas0n/palomar-verify@v1
  with:
    repo-path: "."
    mode: "lean-k167"       # use "full7" when external NDJSON kernels are installed
    check-contract: "true"
    go-version: "1.24"
```

Outputs `ok`, `verdict` (`PASS | FAIL | INCONCLUSIVE`), `trust-profile` (`C0..C3` / `M|T|A`), and `report-path` are exported automatically and summarized in `$GITHUB_STEP_SUMMARY`.

## CLI Usage

```bash
CGO_ENABLED=0 go build -trimpath -o palomar-verify ./cmd/palomar-verify

# Full 7-kernel fail-closed audit (requires K1..K5 binaries via PALOMAR_KERNEL_BIN_DIR, elan bin, or PATH)
./palomar-verify audit ./my-lean-repo --mode=full7 --check-contract --pretty --strip-host-paths

# Minimal CI mode (Lean 4 K1 + K6 + K7; reports palomar_7kernel_passed=false)
./palomar-verify audit ./my-lean-repo --mode=lean-k167 --no-contract --pretty

# Version metadata
./palomar-verify version --pretty
```

Exit code is `0` iff `ok == true`, `1` on any fail-closed or inconclusive verdict, and `2` on invalid CLI arguments. Target repository trees are fingerprinted before and after execution (`zero_writes: true`).

## 7-Kernel Verification Matrix

| Kernel | Check | Mechanism & Fail-Closed Contract |
| :--- | :--- | :--- |
| **K1** | Lean 4 Kernel (`Challenge.lean` / `Axioms.lean`) | Direct read-only `lean` invocation (no `-o` write); rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`. |
| **K2** | `leanchecker-paranoid` | Replays chunked (`<= 22 KiB` argv-safe) `leanexport` NDJSON via independent C++ kernel (`--from-export`). |
| **K3** | `nanoda_bin` | Independent Rust typechecker enforcing `permitted_axioms <= {propext, Classical.choice, Quot.sound}` (`unpermitted_axiom_hard_error: true`). |
| **K4** | `con-leche` | Independent external kernel replay of every exported NDJSON declaration batch. |
| **K5** | `con-ron` (+ optional `lean4lean` probe) | Independent Rust kernel replay; optional `lean4lean` check tolerates toolchain `.olean` header skew gracefully. |
| **K6** | `#trusted_closure` (Compiled `.olean`) | Transitive statement-closure provenance audit (`env.getModuleIdxFor?`); flags `FAIL_STATEMENT_SMUGGLING` on any `Proofs.*` or cross-module `BugInjection.*` leak plus `arXiv:2612.19369` lexical K-hygiene. |
| **K7** | `QED_LEAF` (`arXiv:2612.17783` Eq. 1) | Two-phase gate with structural Advisor Non-Interference: Phase 1 zero-import source + passive `Lean.readModuleData` initializer block (aborts strictly before Phase 2); Phase 2 compiled `.olean` audit for `@[implemented_by]`, `@[extern]`, `unsafe`, `partial`, and exact axioms. |

## K6 / K7 / Contract Hard-Negative Escape Matrix (`9/9` Caught Live on Lean 4.37.0)

| Escape ID | Attack Vector | Expected Fail-Closed Outcome |
| :--- | :--- | :--- |
| **K6-1** | Explicit `Proofs/` `def` referenced in theorem statement | `FAIL_STATEMENT_SMUGGLING` |
| **K6-2** | Inline `match` in `Proofs/` theorem type synthesizing `.match_1` | `FAIL_STATEMENT_SMUGGLING` |
| **K7-1** | Source `initialize bad : Nat ← pure 0` | `PRE_IMPORT_INITIALIZER_BLOCKED:src:*`, `phase2_compiled_scanned: false` |
| **K7-2** | Binary-only `.olean` `initialize` (line scrubbed post-build) | `PRE_IMPORT_INITIALIZER_BLOCKED:olean:*`, `phase2_compiled_scanned: false` |
| **K7-3** | `@[implemented_by]` runtime override in trust-critical module | `TRUST_CRITICAL implemented_by`, K7 `failed` |
| **K7-4** | `@[extern]` FFI declaration in trust-critical module | `TRUST_CRITICAL extern`, K7 `failed` |
| **K7-5** | `partial def` in trust-critical module | `TRUST_CRITICAL partial`, K7 `failed` |
| **K7-6** | `set_option debug.skipKernelTC true` / `sorry` / `native_decide` | `lean_lexical_clean: false`, Trust Profile `C0` |
| **Contract-1** | Tampered `comparator.json` `file_sha256` & `comparator_hash` | `contract.ready: false`, fail closed |

Included third-party fixture `testdata/third_party_fixture/` (`RingBufferCert`, Pure-`Init` Lean `4.37.0`) passes **7/7** Palomar kernels (`PASS_TRUSTED_CLOSURE`, `QED_LEAF passed`, `C3/T`, `zero_writes: true`).

## Build & Verify Locally

```bash
CGO_ENABLED=0 go vet ./...
CGO_ENABLED=0 go test -v -count=1 ./...
```

## References

1. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, LNCS vol. 12699, pp. 625–635, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
2. Palomar Formalization Contract & Multi-Kernel Audit Specification. arXiv:2611.21749, 2026.
3. QED_LEAF Execution-Boundary Audit & Advisor Non-Interference. arXiv:2612.17783, 2026.
4. Lean 4 Checking Classes (`C0..C3`) & Artifact Trust Boundaries (`M|T|A`). arXiv:2612.19369, 2026.

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Architecture, Go implementation, Lean 4 fixtures, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all unit tests, live Lean `4.37.0` hard-negative escapes, and 7-kernel Palomar replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

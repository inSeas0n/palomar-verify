<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="palomar-verify v1.1.0: Standalone Zero-Dependency 8-Kernel Lean 4 Formal Verification Auditor" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# palomar-verify (`v1.1.0`)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Go 1.24](https://img.shields.io/badge/Go-1.24%20Zero%20Deps-00ADD8.svg)](go.mod) [![Palomar 8-Kernel](https://img.shields.io/badge/Palomar-8%20Kernels-0D7A44.svg)](#8-kernel-verification-matrix)

**Standalone, zero-dependency Go CLI and reusable GitHub Action auditing Lean 4 repositories across all 8 Palomar verification kernels (K1..K5 multi-kernel replay, K6 `#trusted_closure`, K7 `QED_LEAF`, and compiled-`.olean` `Expr` K8 `Refuto` with optional auto-detected Z3 `QF_LIA` escalation) plus Palomar contract manifests with strict zero-writes guarantees.**

## 60-Second GitHub Action Adoption

Drop `palomar-verify` into any Lean 4 workflow after `lake build`:

```yaml
- name: Palomar Verify (8-Kernel Lean 4 Auditor)
  id: palomar
  uses: inSeas0n/palomar-verify@v1
  with:
    repo-path: "."
    mode: "lean-k167"       # use "full8" when external NDJSON kernels are installed
    z3: "auto"              # auto | off | require (QF_LIA escalation for Kernel #8)
    check-contract: "true"
    go-version: "1.24"
```

Outputs `ok`, `verdict` (`PASS | FAIL | INCONCLUSIVE`), `trust-profile` (`C0..C3` / `M|T|A`), `kernel8_status` (`PASS_REFUTO_CLEAN | FAIL_REFUTO_VACUOUS | INCONCLUSIVE`), `palomar8_passed`, and `report-path` are exported automatically and summarized in `$GITHUB_STEP_SUMMARY`.

## CLI Usage

```bash
CGO_ENABLED=0 go build -trimpath -o palomar-verify ./cmd/palomar-verify

# Full 8-kernel verification with Palomar contract & auto-detected Z3 QF_LIA
./palomar-verify verify --repo ./my-lean-repo --kernels all --require-palomar-contract --z3 auto --pretty --strip-host-paths

# Targeted kernel subsets (K1..K5 or K6..K8) or minimal CI runner mode
./palomar-verify verify --repo ./my-lean-repo --kernels 6-8 --z3 auto --pretty
./palomar-verify verify --repo ./my-lean-repo --kernels all --allow-missing-external-kernels --out report.json

# Hermetic self-test (builds & audits MiniMerkle + 9/9 live K6/K7/K8 escape fixtures in TempDir)
./palomar-verify self-test --pretty

# Backward-compatible audit subcommand (runs Palomar 8/8 by default)
./palomar-verify audit ./my-lean-repo --mode=full8 --z3=auto --check-contract --pretty --strip-host-paths

# Version & schema metadata
./palomar-verify version --pretty
```

Exit codes are strictly `0` (`PASS`), `1` (`VERIFICATION_FAILED`), and `2` (`CLI_OR_ENV_ERROR`). Target repository trees are cryptographically fingerprinted before and after every audit (`zero_writes: true`).

## 8-Kernel Verification Matrix

| Kernel | Check | Mechanism & Fail-Closed Contract |
| :--- | :--- | :--- |
| **K1** | Lean 4 Kernel (`Challenge.lean` / `Axioms.lean`) | Direct read-only `lean` invocation (no `-o` write); rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`. |
| **K2** | `leanchecker-paranoid` | Replays chunked (`<= 22 KiB` argv-safe) `leanexport` NDJSON via independent C++ kernel (`--from-export`). |
| **K3** | `nanoda_bin` | Independent Rust typechecker enforcing `permitted_axioms <= {propext, Classical.choice, Quot.sound}` (`unpermitted_axiom_hard_error: true`). |
| **K4** | `con-leche` | Independent external kernel replay of every exported NDJSON declaration batch. |
| **K5** | `con-ron` (+ optional `lean4lean` probe) | Independent Rust kernel replay; optional `lean4lean` check tolerates toolchain `.olean` header skew gracefully. |
| **K6** | `#trusted_closure` (Compiled `.olean`) | Transitive statement-closure provenance audit (`env.getModuleIdxFor?`); flags `FAIL_STATEMENT_SMUGGLING` on any `Proofs.*` or cross-module `BugInjection.*` leak plus `arXiv:2612.19369` lexical K-hygiene. |
| **K7** | `QED_LEAF` (`arXiv:2612.17783` Eq. 1) | Two-phase gate with structural Advisor Non-Interference: Phase 1 zero-import source + passive `Lean.readModuleData` initializer block (aborts strictly before Phase 2); Phase 2 compiled `.olean` audit for `@[implemented_by]`, `@[extern]`, `unsafe`, `partial`, and exact axioms. |
| **K8** | `Refuto` (Compiled-`.olean` `Expr`, `arXiv:2612.29792`) | Extracts structured compiled-`.olean` `Expr` ASTs (`top`/`bot`/`bool_lit`/`var`/`const`/`eq`/`lt`/`le`/`not`/`and`/`or`/`imp`/`iff`/`forall`/`exists`/`nat_match`/`ite`) directly from `env.constants`; enforces polarity-aware triviality refutation (`refuted_triv_true_pos`, `refuted_triv_false_neg`), vacuous antecedent refutation (`refuted_vacuous_antecedent`), Padoa-separation boundary-guard audit (`refuted_padoa_underconstrained`), honest witness classification (`witnessed` / `unverified_quantified_or_complex` / `refuted_vacuous`), and optional auto-detected `z3 -in -smt2` `QF_LIA` escalation (`--z3 auto\|off\|require`). |

## K6 / K7 / K8 Hard-Negative Escape & Vacuity Matrix (`9/9` Caught Live on Lean 4.37.0)

| # | Escape ID | Attack / Vacuity Vector | Expected Fail-Closed Outcome |
| :-: | :--- | :--- | :--- |
| 1 | `k6_statement_smuggle` | Explicit `Proofs/` `def` referenced in theorem statement | `FAIL_STATEMENT_SMUGGLING` |
| 2 | `k6_inline_match` | Inline `match` in `Proofs/` theorem type synthesizing `.match_1` | `FAIL_STATEMENT_SMUGGLING` (`.match_1`) |
| 3 | `k7_initialize_binary` | Binary-only `.olean` `initialize` (line scrubbed from source post-build) | `PRE_IMPORT_INITIALIZER_BLOCKED:olean:*`, `phase2_compiled_scanned: false` |
| 4 | `k7_implemented_by` | `@[implemented_by]` runtime override in `Spec/` | `TRUST_CRITICAL implemented_by`, K7 `failed` |
| 5 | `k7_extern_unsafe` | `@[extern]` FFI + `unsafe` declaration in `Spec/` | `TRUST_CRITICAL extern` + `unsafe`, K7 `failed` |
| 6 | `k7_partial_and_skip_tc` | `partial def` + `set_option debug.skipKernelTC true` | `TRUST_CRITICAL partial`, `lean_lexical_clean: false`, `C0` |
| 7 | `k8_v01_triv_true_pos` | `def IsSafePos (x : Nat) : Prop := x = x ∨ x < 0` | Passes K1–K7 (`[]` axioms), refuted by K8 `refuted_triv_true_pos` |
| 8 | `k8_v02_triv_false_neg` | `def ValidInputNeg (x : Nat) : Prop := x < x` antecedent | Passes K1–K7 (`[]` axioms), refuted by K8 `refuted_triv_false_neg` + `refuted_vacuous_antecedent` |
| 9 | `k8_v03_padoa_underconstrained` | `match r with \| 0 => True \| _ + 1 => n < r` with retained `1 ≤ r` theorem | Passes K1–K7 (`[]` axioms), refuted by K8 `refuted_padoa_underconstrained` |

Included independent third-party fixture `testdata/third_party_fixture/` (**`MiniMerkle`**, Pure-`Init` Lean `4.37.0` RFC 6962 `0x00`/`0x01` domain-separated Merkle tag & inclusion-proof formalization with explicit non-vacuity witness) passes full **Palomar 8/8** (`PASS_TRUSTED_CLOSURE`, `QED_LEAF passed`, `PASS_REFUTO_CLEAN`, `C3/T`, `zero_writes: true`).

## Build & Verify Locally

```bash
CGO_ENABLED=0 go vet ./...
CGO_ENABLED=0 go test -v -count=1 ./...
CGO_ENABLED=0 go build -trimpath -o palomar-verify ./cmd/palomar-verify
./palomar-verify self-test --pretty
```

## References

1. Leonardo de Moura and Sebastian Ullrich. *The Lean 4 Theorem Prover and Programming Language*. CADE 28, LNCS vol. 12699, pp. 625–635, 2021. DOI: `10.1007/978-3-030-79876-5_37`.
2. Palomar Formalization Contract & Multi-Kernel Audit Specification. arXiv:2611.21749, 2026.
3. QED_LEAF Execution-Boundary Audit & Advisor Non-Interference. arXiv:2612.17783, 2026.
4. Lean 4 Checking Classes (`C0..C3`) & Artifact Trust Boundaries (`M|T|A`). arXiv:2612.19369, 2026.
5. Refuto: Polarity-Aware Spec-Vacuity & Padoa-Separation Auditing for Formal Specifications. arXiv:2612.29792, 2026.

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Architecture, Go implementation, Lean 4 fixtures, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all unit tests, live Lean `4.37.0` K6/K7/K8 escapes, Z3 `QF_LIA` checks, and 8-kernel Palomar replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

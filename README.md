<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="palomar-verify v1.2.1: Standalone Zero-Dependency 8-Kernel Lean 4 Formal Verification Auditor & Proof-Carrying Attestation Engine" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · Related: [`constellation-core`](https://doi.org/10.5281/zenodo.25448872) · [`systems`](https://jordanendres.com/systems) · [Agent Index](llms.txt)
<!-- fleet:constellation:end -->

# palomar-verify (`v1.2.1`)

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE) [![Go 1.24](https://img.shields.io/badge/Go-1.24%20Zero%20Deps-00ADD8.svg)](go.mod) [![Palomar 8-Kernel](https://img.shields.io/badge/Palomar-8%20Kernels-0D7A44.svg)](#8-kernel-verification-matrix) [![in-toto v1 DSSE](https://img.shields.io/badge/Attestation-in--toto%20v1%20DSSE-6D28D9.svg)](#proof-carrying-supply-chain-attestation-engine)

**Standalone, zero-dependency Go CLI and reusable GitHub Action auditing Lean 4 repositories across all 8 Palomar verification kernels (K1..K5 multi-kernel replay, K6 `#trusted_closure`, K7 `QED_LEAF`, and compiled-`.olean` `Expr` K8 `Refuto` with arbitrary-precision `BigNat`, multi-root `main` isolation, and optional Z3 `QF_LIA` escalation) and emitting offline-verifiable `in-toto v1` DSSE Ed25519 + RFC 6962 `0x00`/`0x01` Merkle + `n >= 3f + 1` distinct-witness BFT proof-carrying attestations.**

## 60-Second GitHub Action Adoption

Drop `palomar-verify` into any Lean 4 workflow after `lake build`:

```yaml
- name: Palomar Verify (8-Kernel Lean 4 Auditor & Attester)
  id: palomar
  uses: inSeas0n/palomar-verify@v1
  with:
    repo-path: "."
    mode: "lean-k167"       # use "full8" when external NDJSON kernels are installed
    z3: "auto"              # auto | off | require (QF_LIA escalation for Kernel #8)
    check-contract: "true"
    attest: "true"          # optional: emit signed in-toto v1 DSSE + RFC 6962 bundle
    go-version: "1.24"
```

Outputs `ok`, `verdict` (`PASS | FAIL | INCONCLUSIVE`), `trust-profile` (`C0..C3` / `M|T|A`), `kernel8_status`, `palomar8_passed`, `report-path`, and `attestation-path` are exported automatically and summarized in `$GITHUB_STEP_SUMMARY`.

## CLI Usage

```bash
CGO_ENABLED=0 go build -trimpath -o palomar-verify ./cmd/palomar-verify

# Full 8-kernel verification with Palomar contract & auto-detected Z3 QF_LIA
./palomar-verify verify --repo ./my-lean-repo --kernels all --require-palomar-contract --z3 auto --pretty --strip-host-paths

# Generate zero-dep Ed25519 keys, attest a verified repo, and run 6-lock offline OS/CI admission
./palomar-verify keygen --out signer.json --pub-out signer.pub.json --name ci-signer
./palomar-verify attest --repo ./my-lean-repo --signer-key signer.json \
  --witness-keys w1.json,w2.json,w3.json --witness-pub-keys w4.pub.json \
  --f-byzantine 1 --out bundle.json --trust-root-out trust_root.json --policy-out policy.json --pretty
./palomar-verify verify-attestation --bundle bundle.json --trust-root trust_root.json \
  --policy policy.json --repo ./my-lean-repo --pretty

# Hermetic self-test (MiniMerkle 8/8 + 12/12 live K6/K7/K8 & attestation escape fixtures)
./palomar-verify self-test --pretty
```

Exit codes are strictly `0` (`PASS` / `ADMIT`), `1` (`VERIFICATION_FAILED` / `DENY`), and `2` (`CLI_OR_ENV_ERROR`). Target repository trees are cryptographically fingerprinted before and after every audit (`zero_writes: true`).

## 8-Kernel Verification Matrix

| Kernel | Check | Mechanism & Fail-Closed Contract |
| :--- | :--- | :--- |
| **K1** | Lean 4 Kernel (`Challenge.lean` / `Axioms.lean`) | Direct read-only `lean` invocation (no `-o` write); rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`. |
| **K2–K5** | `leanchecker-paranoid`, `nanoda_bin`, `con-leche`, `con-ron` | Replays chunked (`<= 22 KiB` argv-safe) `leanexport` NDJSON across 4 independent C++/Rust kernels (`unpermitted_axiom_hard_error: true`). |
| **K6** | `#trusted_closure` (Compiled `.olean`) | Transitive statement-closure provenance audit (`env.getModuleIdxFor?`); flags `FAIL_STATEMENT_SMUGGLING` on any `Proofs.*` or cross-module `BugInjection.*` leak plus `arXiv:2612.19369` lexical K-hygiene. |
| **K7** | `QED_LEAF` (`arXiv:2612.17783` Eq. 1) | Two-phase gate with Advisor Non-Interference: Phase 1 zero-import source + passive `Lean.readModuleData` initializer block; Phase 2 compiled `.olean` audit with isolated per-entrypoint `main` partitioning (`Emit*` CLI driver parity) for `@[implemented_by]`, `@[extern]`, `unsafe`, `partial`, and exact axioms. |
| **K8** | `Refuto` (Compiled-`.olean` `Expr`, `arXiv:2612.29792`) | Arbitrary-precision `BigNat` (`>= 2^64` / `2^255-19`) compiled-`.olean` `Expr` extraction; polarity-aware triviality, vacuous-antecedent, and Padoa-separation auditing; theorem-linked vs. unreferenced `Fin -> Bool` advisory separation (`UNREFERENCED_CONCRETE_BOOL_DATA`); optional auto-detected `z3 -in -smt2` `QF_LIA` escalation. |

## Proof-Carrying Supply-Chain Attestation Engine

`palomar-verify v1.2.0` ships a zero-dependency Go stdlib (`crypto/ed25519`, `crypto/sha256`) proof-carrying attestation stack paired with a self-hosted Pure-`Init` Lean `4.37.0` soundness proof (`testdata/attest_spec/ProofCarryingAttest.lean`, `5/6` zero-axiom `[]`, `1/6` `[propext]`):

- **in-toto Statement v1 + DSSE v1 PAE (`crypto/ed25519`):** Binds repo subject SHA-256 digests (`SHA256SUMS.txt`, `comparator.json`, `upstream_pin.json`, binaries) to live Palomar 8-kernel receipts via length-prefixed `DSSEv1` Pre-Authentication Encoding.
- **RFC 6962 `0x00`/`0x01` Transparency Log:** Anchors canonical DSSE envelopes with domain-separated leaf (`0x00`) and interior-node (`0x01`) SHA-256 hashing, preventing interior-node second-preimage forgery.
- **`n >= 3f + 1` Distinct-Witness BFT Checkpoint (`q >= n - f`):** C2SP-style signed tree head deduplicating cosignatures by raw 32-byte public key (blocking Sybil witness key replay) and enforcing monotonic `tree_size >= pinned_tree_size` anti-rollback.
- **Fail-Closed 6-Lock Admission Gate (`verify-attestation`):** Admits (`ADMIT`, exit `0`) iff all 6 locks pass: (1) on-disk subject SHA-256s, (2) DSSE PAE Ed25519 signature, (3) RFC 6962 Merkle inclusion, (4) distinct-witness BFT quorum + anti-rollback, (5) Formal Verification Policy (kernels, K6/K7/K8, axioms, TCB %), and (6) zero host-path leaks.

## Live Escape & Vacuity Self-Test Matrix (`12/12` Caught on Lean 4.37.0)

| # | Escape ID | Attack / Regression Vector | Fail-Closed Outcome |
| :-: | :--- | :--- | :--- |
| 1–2 | `k6_statement_smuggle`, `k6_inline_match` | `Proofs/` `def` or synthesized `.match_1` in theorem type | `FAIL_STATEMENT_SMUGGLING` |
| 3–6 | `k7_initialize_binary`, `k7_implemented_by`, `k7_extern_unsafe`, `k7_partial_and_skip_tc` | Binary-only `.olean` `initialize`, `@[implemented_by]`, `@[extern]`/`unsafe`, `partial` + `skipKernelTC` | Blocked pre-import (`phase2=false`) / `TRUST_CRITICAL` / `C0` |
| 7–9 | `k8_v01_triv_true_pos`, `k8_v02_triv_false_neg`, `k8_v03_padoa_underconstrained` | Trivial-true, trivial-false, and Padoa guarded zero-override specs passing K1–K7 (`[]` axioms) | Refuted by K8 `FAIL_REFUTO_VACUOUS` |
| 10 | `k8_bignat_gt_int64` | `2^64` & `2^255 - 19` Lean `Nat` literals alongside a vacuous spec | Parses cleanly via `BigNat`, catches `refuted_triv_true_pos` |
| 11 | `k67_dual_root_main` | Dual `main`-exporting modules (`EmitGoldenVectors` + `Proofs/EscapeProofs` with `partial`) | Isolated per-`main` audit avoids collision, catches `TRUST_CRITICAL partial` |
| 12 | `attest_tamper_sybil_second_preimage` | Clean 3-of-4 bundle vs. 1-byte subject tamper, Sybil witness replay, and RFC 6962 `0x01` forgery | Clean `ADMIT`; all 3 adversarial faults `DENY` |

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
6. Ben Laurie, Adam Langley, and Emilia Kasper. *Certificate Transparency*. IETF RFC 6962, 2013.

## Attribution, License & Affiliation Disclaimer

- **Author:** Jordan D. Endres (`Independent Researcher`, Madison, WI; `company: null`; ORCID: [0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X); [jordanendres.com](https://jordanendres.com); GitHub: [@inSeas0n](https://github.com/inSeas0n); HuggingFace: [@jdendres93](https://huggingface.co/jdendres93)).
- **AI Assistance Disclosure:** Architecture, Go implementation, Lean 4 fixtures, and verification gates were directed and reviewed by Jordan D. Endres with AI assistance from **Gemini 4 Neon xHigh**; all unit tests, `12/12` live escapes, self-hosted Lean proofs, Z3 checks, and 8-kernel Palomar replays were machine-checked.
- **License:** MIT (`LICENSE`).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

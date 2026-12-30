# Agent Workspace Guidelines (`palomar-verify` v1.3.0)

- **Zero External Go Deps:** Keep `go.mod` free of `require` (`go 1.24`, no `go.sum`). Build/test with `CGO_ENABLED=0`, `CUDA_VISIBLE_DEVICES=-1`, `ELAN_NO_UPDATE=1`.
- **Fail-Closed Zero-Writes:** `palomar.Audit` must preserve `zero_writes: true` via `SnapshotTree`. K7 Phase 1 (source + passive `.olean` initializer scan) must run before any `.olean` import.
- **Megascale Streaming Slicer (`ndjson_fastscan.go`, `ndjson_slicer_stream.go`):** Keep 3-pass reverse-scan `rank1` output bit-identical (`OutputSHA256`) to `SliceNDJSONExport`, zero-alloc on hot `in`/`il`/`ie` lines, and `< 1.0 GB` RSS (auto-streaming `>= 16 MiB`).
- **K8 Refuto & SpecConeAudit v2:** Keep compiled-`.olean` K8 (`kernel8_refuto.go`) free of false positives on opaque terms/disproofs, Z3 `require` fail-closed, and `SpecConeAudit v2` (`speccone.go`) deterministic and trap-quarantined.
- **Hygiene & Isolation:** Enforce 100% LF (`0` `\r`), zero host-path leaks (`--strip-host-paths`), zero committed `.exe`/`.lake/`, and refreshed `SHA256SUMS.txt`. Run Lean test mutations in temp dirs; keep `testdata/third_party_fixture/` free of `.lake/`.
- **Verification Gates:** Pass `go vet ./...`, `go test -count=1 ./...`, `self-test --strip-host-paths` (`16/16` + `MiniMerkle`), and `verify --repo testdata/megascale_spec --require-palomar-contract` (`8/8`, `C3/A`).

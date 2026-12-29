# Agent Workspace Guidelines (`palomar-verify` v1.0.0)

- **Zero External Go Dependencies:** Keep `go.mod` strictly free of `require` directives (`module github.com/inSeas0n/palomar-verify`, `go 1.24`). Build and test with `CGO_ENABLED=0`, `CUDA_VISIBLE_DEVICES=-1`, and `ELAN_NO_UPDATE=1`.
- **Fail-Closed Zero-Writes Invariant:** `palomar.Audit` must never mutate the target repository tree (`zero_writes: true` verified via `SnapshotTree`). Kernel #7 Phase 1 (`scanPhase1PreImportInitializers` + passive `Lean.readModuleData`) must run strictly before any candidate `.olean` import (`Phase2CompiledScanned == false` when blocked).
- **Line Endings & Sanitization:** Enforce 100% LF line endings (`.gitattributes`: `* text=auto eol=lf`). Never commit compiled binaries (`.exe`), `.lake/` build outputs, or host-local workstation paths; use `--strip-host-paths` for archival receipts.
- **Fixture Isolation:** Run all Lean 4 builds and escape mutations inside `t.TempDir()` — never leave `.lake/` outputs inside `testdata/third_party_fixture/`. Keep negative escape `.lean` fixtures named `neg_*.lean`.
- **Verification Gates:** Run `CGO_ENABLED=0 go vet ./...` and `CGO_ENABLED=0 go test -v -count=1 ./...` before committing; verify 9/9 hard-negative escapes and 7/7 positive audit on `testdata/third_party_fixture`.

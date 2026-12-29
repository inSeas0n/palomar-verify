package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	palomarverify "github.com/inSeas0n/palomar-verify"
	"github.com/inSeas0n/palomar-verify/internal/palomar"
)

func usage() string {
	return strings.TrimSpace(`palomar-verify — Standalone zero-dependency 8-kernel Lean 4 formal verification auditor

Usage:
  palomar-verify verify [--repo <dir>] [flags]
  palomar-verify audit <repo-path> [flags]
  palomar-verify self-test [--json] [--pretty] [--z3 auto|off|require] [--strip-host-paths]
  palomar-verify version [--json] [--pretty]
  palomar-verify --help

Verify Flags:
  --repo <dir>                      Target Lean 4 repository (or positional <repo>; default: .)
  --kernels all|1-5|6-8             Kernel subset to run (default: all)
  --require-palomar-contract        Require Palomar contract manifests (comparator.json, formalization.yaml, Challenge.lean)
  --allow-missing-external-kernels  Allow absent K2..K5 external NDJSON binaries (sets palomar_8kernel_passed=false)
  --z3 auto|off|require             Z3 QF_LIA SMT-LIB2 escalation for Kernel #8 Refuto (default: auto)
  --kernel-bin-dir <dir>            Override directory for external kernel binaries (or set PALOMAR_KERNEL_BIN_DIR)
  --json                            Emit JSON output (default)
  --pretty                          Pretty-print JSON output
  --strip-host-paths                Sanitize host paths and omit volatile duration_ms for archival receipts
  --out <file>                      Write JSON report to <file> in addition to stdout

Audit Flags (backward-compatible Palomar 8/8 command):
  --mode=full8|full7|lean-k167      Verification mode (default: full8)
  --z3=auto|off|require             Z3 QF_LIA SMT-LIB2 escalation for Kernel #8 Refuto (default: auto)
  --check-contract                  Validate Palomar contract files (default: true)
  --no-contract                     Skip Palomar contract validation
  --allow-missing-external-kernels  Allow absent K2..K5 external NDJSON binaries
  --kernel-bin-dir=<dir>            Override directory for external kernel binaries
  --strip-host-paths                Sanitize host paths and omit volatile duration_ms
  --json                            Emit JSON output (default)
  --pretty                          Pretty-print JSON output
  --out=<file>                      Write JSON report to <file>

Exit Codes:
  0  PASS (ok == true)
  1  VERIFICATION_FAILED (fail-closed or inconclusive)
  2  CLI_OR_ENV_ERROR (invalid CLI arguments or environment error)`)
}

func emitJSON(v any, pretty bool, outPath string) int {
	var raw []byte
	var err error
	if pretty {
		raw, err = json.MarshalIndent(v, "", "  ")
	} else {
		raw, err = json.Marshal(v)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: marshal JSON output: %v\n", err)
		return 2
	}
	if outPath != "" {
		if dir := filepath.Dir(outPath); dir != "" && dir != "." {
			if mkErr := os.MkdirAll(dir, 0o755); mkErr != nil {
				fmt.Fprintf(os.Stderr, "error: create output dir for %s: %v\n", outPath, mkErr)
				return 2
			}
		}
		if wErr := os.WriteFile(outPath, append(raw, '\n'), 0o644); wErr != nil {
			fmt.Fprintf(os.Stderr, "error: write output file %s: %v\n", outPath, wErr)
			return 2
		}
	}
	fmt.Println(string(raw))
	return 0
}

func validateFlagValue(flagName, val string, allowed ...string) bool {
	low := strings.ToLower(strings.TrimSpace(val))
	for _, a := range allowed {
		if low == a {
			return true
		}
	}
	fmt.Fprintf(os.Stderr, "error: invalid value %q for %s (expected %s)\n", val, flagName, strings.Join(allowed, "|"))
	return false
}

func runVerifyCLI(args []string) int {
	opts := palomar.AuditOptions{
		Mode:          palomar.ModeFull8,
		Kernels:       palomar.KernelsAll,
		CheckContract: false,
		Z3Mode:        palomar.Z3ModeAuto,
	}
	pretty := false
	outPath := ""
	repoFlagSet := false
	var positional []string

	for i := 0; i < len(args); i++ {
		arg := args[i]
		switch {
		case arg == "--help" || arg == "-h" || arg == "-help":
			fmt.Println(usage())
			return 0
		case arg == "--json":
			// JSON is the default structured output format.
		case arg == "--pretty":
			pretty = true
		case arg == "--require-palomar-contract" || arg == "--check-contract":
			opts.CheckContract = true
		case arg == "--no-contract":
			opts.CheckContract = false
		case arg == "--allow-missing-external-kernels":
			opts.AllowMissingExternalKernels = true
		case arg == "--strip-host-paths":
			opts.StripHostPaths = true
		case arg == "--repo":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --repo")
				return 2
			}
			i++
			opts.RepoPath = args[i]
			repoFlagSet = true
		case strings.HasPrefix(arg, "--repo="):
			opts.RepoPath = strings.TrimPrefix(arg, "--repo=")
			repoFlagSet = true
		case arg == "--kernels":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --kernels")
				return 2
			}
			i++
			opts.Kernels = args[i]
		case strings.HasPrefix(arg, "--kernels="):
			opts.Kernels = strings.TrimPrefix(arg, "--kernels=")
		case arg == "--z3":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --z3")
				return 2
			}
			i++
			opts.Z3Mode = args[i]
		case strings.HasPrefix(arg, "--z3="):
			opts.Z3Mode = strings.TrimPrefix(arg, "--z3=")
		case arg == "--kernel-bin-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --kernel-bin-dir")
				return 2
			}
			i++
			opts.KernelBinDir = args[i]
		case strings.HasPrefix(arg, "--kernel-bin-dir="):
			opts.KernelBinDir = strings.TrimPrefix(arg, "--kernel-bin-dir=")
		case arg == "--out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --out")
				return 2
			}
			i++
			outPath = args[i]
		case strings.HasPrefix(arg, "--out="):
			outPath = strings.TrimPrefix(arg, "--out=")
		case strings.HasPrefix(arg, "-"):
			fmt.Fprintf(os.Stderr, "error: unknown flag %q\n", arg)
			return 2
		default:
			positional = append(positional, arg)
		}
	}

	if !validateFlagValue("--kernels", opts.Kernels, palomar.KernelsAll, palomar.Kernels1To5, palomar.Kernels6To8) {
		return 2
	}
	if !validateFlagValue("--z3", opts.Z3Mode, palomar.Z3ModeAuto, palomar.Z3ModeOff, palomar.Z3ModeRequire) {
		return 2
	}
	if repoFlagSet && len(positional) > 0 {
		fmt.Fprintf(os.Stderr, "error: unexpected extra positional arguments when --repo is set: %v\n", positional)
		return 2
	}
	if len(positional) > 1 {
		fmt.Fprintf(os.Stderr, "error: unexpected extra arguments: %v\n", positional[1:])
		return 2
	}
	if !repoFlagSet {
		if len(positional) == 1 {
			opts.RepoPath = positional[0]
		} else {
			opts.RepoPath = "."
		}
	}

	rep := palomar.Audit(context.Background(), opts)
	if rc := emitJSON(rep, pretty, outPath); rc != 0 {
		return rc
	}
	if !rep.OK {
		return 1
	}
	return 0
}

func runAuditCLI(args []string) int {
	opts := palomar.AuditOptions{
		Mode:          palomar.ModeFull8,
		Kernels:       palomar.KernelsAll,
		CheckContract: true,
		Z3Mode:        palomar.Z3ModeAuto,
	}
	pretty := false
	outPath := ""
	var positional []string

	for i := 0; i < len(args); i++ {
		arg := args[i]
		switch {
		case arg == "--help" || arg == "-h" || arg == "-help":
			fmt.Println(usage())
			return 0
		case arg == "--json":
			// JSON is the default structured output format.
		case arg == "--pretty":
			pretty = true
		case arg == "--check-contract" || arg == "--require-palomar-contract":
			opts.CheckContract = true
		case arg == "--no-contract":
			opts.CheckContract = false
		case arg == "--allow-missing-external-kernels":
			opts.AllowMissingExternalKernels = true
		case arg == "--strip-host-paths":
			opts.StripHostPaths = true
		case arg == "--mode":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --mode")
				return 2
			}
			i++
			opts.Mode = args[i]
		case strings.HasPrefix(arg, "--mode="):
			opts.Mode = strings.TrimPrefix(arg, "--mode=")
		case arg == "--z3":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --z3")
				return 2
			}
			i++
			opts.Z3Mode = args[i]
		case strings.HasPrefix(arg, "--z3="):
			opts.Z3Mode = strings.TrimPrefix(arg, "--z3=")
		case arg == "--kernel-bin-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --kernel-bin-dir")
				return 2
			}
			i++
			opts.KernelBinDir = args[i]
		case strings.HasPrefix(arg, "--kernel-bin-dir="):
			opts.KernelBinDir = strings.TrimPrefix(arg, "--kernel-bin-dir=")
		case arg == "--out":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --out")
				return 2
			}
			i++
			outPath = args[i]
		case strings.HasPrefix(arg, "--out="):
			outPath = strings.TrimPrefix(arg, "--out=")
		case strings.HasPrefix(arg, "-"):
			fmt.Fprintf(os.Stderr, "error: unknown flag %q\n", arg)
			return 2
		default:
			positional = append(positional, arg)
		}
	}

	if !validateFlagValue("--mode", opts.Mode, palomar.ModeFull8, palomar.ModeFull7, palomar.ModeLeanK167) {
		return 2
	}
	if !validateFlagValue("--z3", opts.Z3Mode, palomar.Z3ModeAuto, palomar.Z3ModeOff, palomar.Z3ModeRequire) {
		return 2
	}
	if len(positional) == 0 {
		fmt.Fprintln(os.Stderr, "error: audit requires <repo-path>")
		fmt.Fprintln(os.Stderr, usage())
		return 2
	}
	if len(positional) > 1 {
		fmt.Fprintf(os.Stderr, "error: unexpected extra arguments: %v\n", positional[1:])
		return 2
	}
	opts.RepoPath = positional[0]

	rep := palomar.Audit(context.Background(), opts)
	if rc := emitJSON(rep, pretty, outPath); rc != 0 {
		return rc
	}
	if !rep.OK {
		return 1
	}
	return 0
}

func runSelfTestCLI(args []string) int {
	opts := palomar.SelfTestOptions{
		Z3Mode: palomar.Z3ModeAuto,
	}
	pretty := false

	for i := 0; i < len(args); i++ {
		arg := args[i]
		switch {
		case arg == "--help" || arg == "-h":
			fmt.Println(usage())
			return 0
		case arg == "--json":
			// JSON is the default structured output format.
		case arg == "--pretty":
			pretty = true
		case arg == "--strip-host-paths":
			opts.StripHostPaths = true
		case arg == "--z3":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --z3")
				return 2
			}
			i++
			opts.Z3Mode = args[i]
		case strings.HasPrefix(arg, "--z3="):
			opts.Z3Mode = strings.TrimPrefix(arg, "--z3=")
		case arg == "--kernel-bin-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --kernel-bin-dir")
				return 2
			}
			i++
			opts.KernelBinDir = args[i]
		case strings.HasPrefix(arg, "--kernel-bin-dir="):
			opts.KernelBinDir = strings.TrimPrefix(arg, "--kernel-bin-dir=")
		default:
			fmt.Fprintf(os.Stderr, "error: unknown self-test flag %q\n", arg)
			return 2
		}
	}

	if !validateFlagValue("--z3", opts.Z3Mode, palomar.Z3ModeAuto, palomar.Z3ModeOff, palomar.Z3ModeRequire) {
		return 2
	}

	rep := palomar.RunSelfTest(context.Background(), palomarverify.FixturesFS, opts)
	if rc := emitJSON(rep, pretty, ""); rc != 0 {
		return rc
	}
	if !rep.OK {
		return 1
	}
	return 0
}

func runVersionCLI(args []string) int {
	asJSON := false
	pretty := false
	for _, a := range args {
		switch a {
		case "--json":
			asJSON = true
		case "--pretty":
			asJSON = true
			pretty = true
		case "--help", "-h":
			fmt.Println(usage())
			return 0
		default:
			fmt.Fprintf(os.Stderr, "error: unknown version flag %q\n", a)
			return 2
		}
	}
	if !asJSON {
		fmt.Printf("palomar-verify v%s\n", palomar.Version)
		return 0
	}
	payload := struct {
		Name                 string `json:"name"`
		Version              string `json:"version"`
		Kernel7SchemaVersion string `json:"kernel7_schema_version"`
		Kernel8SchemaVersion string `json:"kernel8_schema_version"`
	}{
		Name:                 "palomar-verify",
		Version:              palomar.Version,
		Kernel7SchemaVersion: palomar.Kernel7SchemaVersion,
		Kernel8SchemaVersion: palomar.Kernel8SchemaVersion,
	}
	var out []byte
	if pretty {
		out, _ = json.MarshalIndent(payload, "", "  ")
	} else {
		out, _ = json.Marshal(payload)
	}
	fmt.Println(string(out))
	return 0
}

func main() {
	os.Exit(run(os.Args[1:]))
}

func run(args []string) int {
	if len(args) == 0 {
		fmt.Fprintln(os.Stderr, usage())
		return 2
	}
	switch args[0] {
	case "verify":
		return runVerifyCLI(args[1:])
	case "audit":
		return runAuditCLI(args[1:])
	case "self-test":
		return runSelfTestCLI(args[1:])
	case "version", "--version", "-v":
		return runVersionCLI(args[1:])
	case "--help", "-h", "-help", "help":
		fmt.Println(usage())
		return 0
	default:
		fmt.Fprintf(os.Stderr, "error: unknown command %q\n\n%s\n", args[0], usage())
		return 2
	}
}

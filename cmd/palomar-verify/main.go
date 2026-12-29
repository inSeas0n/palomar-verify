package main

import (
	"context"
	"encoding/json"
	"fmt"
	"os"
	"strings"

	"github.com/inSeas0n/palomar-verify/internal/palomar"
)

func usage() string {
	return strings.TrimSpace(`palomar-verify — Standalone zero-dependency 7-kernel Lean 4 formal verification auditor

Usage:
  palomar-verify audit <repo-path> [flags]
  palomar-verify version [--json] [--pretty]
  palomar-verify --help

Audit Flags:
  --mode=full7|lean-k167   Verification mode (default: full7; lean-k167 skips external NDJSON kernels)
  --check-contract         Validate Palomar contract files (default: true)
  --no-contract            Skip Palomar contract validation
  --kernel-bin-dir=<dir>   Override directory for external kernel binaries (or set PALOMAR_KERNEL_BIN_DIR)
  --strip-host-paths       Sanitize host paths and omit volatile duration_ms for archival receipts
  --pretty                 Pretty-print JSON output

Exit Codes:
  0  Audit passed (ok == true)
  1  Audit failed or inconclusive (fail-closed)
  2  Invalid CLI arguments`)
}

func runAuditCLI(args []string) int {
	opts := palomar.AuditOptions{
		Mode:          palomar.ModeFull7,
		CheckContract: true,
	}
	pretty := false
	var positional []string

	for i := 0; i < len(args); i++ {
		arg := args[i]
		switch {
		case arg == "--help" || arg == "-h" || arg == "-help":
			fmt.Println(usage())
			return 0
		case arg == "--pretty":
			pretty = true
		case arg == "--check-contract":
			opts.CheckContract = true
		case arg == "--no-contract":
			opts.CheckContract = false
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
		case arg == "--kernel-bin-dir":
			if i+1 >= len(args) {
				fmt.Fprintln(os.Stderr, "error: missing value for --kernel-bin-dir")
				return 2
			}
			i++
			opts.KernelBinDir = args[i]
		case strings.HasPrefix(arg, "--kernel-bin-dir="):
			opts.KernelBinDir = strings.TrimPrefix(arg, "--kernel-bin-dir=")
		case strings.HasPrefix(arg, "-"):
			fmt.Fprintf(os.Stderr, "error: unknown flag %q\n", arg)
			return 2
		default:
			positional = append(positional, arg)
		}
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
	var raw []byte
	var err error
	if pretty {
		raw, err = json.MarshalIndent(rep, "", "  ")
	} else {
		raw, err = json.Marshal(rep)
	}
	if err != nil {
		fmt.Fprintf(os.Stderr, "error: marshal audit report: %v\n", err)
		return 1
	}
	fmt.Println(string(raw))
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
	}{
		Name:                 "palomar-verify",
		Version:              palomar.Version,
		Kernel7SchemaVersion: palomar.Kernel7SchemaVersion,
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
	case "audit":
		return runAuditCLI(args[1:])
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

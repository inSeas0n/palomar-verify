package palomar

import (
	"context"
	"errors"
	"fmt"
	"os/exec"
	"strings"
)

type mimallocCtxKey struct{}

func withMimallocCollect(ctx context.Context, collect int) context.Context {
	if collect <= 0 {
		return ctx
	}
	return context.WithValue(ctx, mimallocCtxKey{}, collect)
}

func mimallocCollectFromCtx(ctx context.Context) int {
	if ctx == nil {
		return 0
	}
	if v, ok := ctx.Value(mimallocCtxKey{}).(int); ok && v > 0 {
		return v
	}
	return 0
}

// KernelVerdict is the 5-state machine-readable outcome of executing a single
// verification kernel, distinguishing mathematical soundness rejections from
// resource exhaustion, export/arena limits, and unsupported kernel features
// (Post-GLn laws PG2-1 and PG2-2).
type KernelVerdict string

const (
	KernelVerdictPass               KernelVerdict = "PASS"
	KernelVerdictReject             KernelVerdict = "REJECT"
	KernelVerdictNoVerdictOOM       KernelVerdict = "NO_VERDICT_OOM"
	KernelVerdictExportLimit        KernelVerdict = "NO_VERDICT_EXPORT_LIMIT"
	KernelVerdictUnsupportedFeature KernelVerdict = "NO_VERDICT_UNSUPPORTED_FEATURE"
)

// DefaultMaxExportBytes caps a single monolithic NDJSON export before failing
// closed with NO_VERDICT_EXPORT_LIMIT when --max-export-bytes is set (0 = unlimited).
const DefaultMaxExportBytes int64 = 0

// DefaultConRonExprBudget is a conservative default expression-count ceiling for
// per-theorem con-ron cone slices (well below con-ron's ~1.18B-line arena cliff).
const DefaultConRonExprBudget int = 50_000_000

// KernelExecutionOutcome captures structured 5-state attribution for one kernel run.
type KernelExecutionOutcome struct {
	Kernel      string        `json:"kernel"`
	Verdict     KernelVerdict `json:"verdict"`
	ExitCode    int           `json:"exit_code"`
	ExportBytes int64         `json:"export_bytes,omitempty"`
	Detail      string        `json:"detail,omitempty"`
}

// QuorumSummary records fail-closed multi-kernel quorum accounting (PG2-1).
type QuorumSummary struct {
	Required    int  `json:"required"`
	Passed      int  `json:"passed"`
	Rejected    int  `json:"rejected"`
	OOM         int  `json:"oom"`
	ExportLimit int  `json:"export_limit"`
	Unsupported int  `json:"unsupported"`
	Sealed      bool `json:"sealed"`
}

// ExtractExitCode extracts the process exit status from err (0 if err == nil,
// -1 if err is non-nil without an *exec.ExitError).
func ExtractExitCode(err error) int {
	if err == nil {
		return 0
	}
	var exitErr *exec.ExitError
	if errors.As(err, &exitErr) {
		return exitErr.ExitCode()
	}
	return -1
}

// MimallocEnv returns the environment override slice enabling mimalloc deferred
// collection (e.g. MIMALLOC_GENERIC_COLLECT=1000000), proven to yield 3-5x
// kernel replay speedups on multi-GB Lean exports.
func MimallocEnv(collect int) []string {
	if collect <= 0 {
		return nil
	}
	return []string{fmt.Sprintf("MIMALLOC_GENERIC_COLLECT=%d", collect)}
}

// ClassifyKernelExecution maps a kernel process result and stderr/export metrics
// into the fail-closed 5-state KernelVerdict enum (PG2-2).
//
// Precedence:
//  1. Explicit export byte-budget overflow -> NO_VERDICT_EXPORT_LIMIT
//  2. Zero error (exitCode == 0 && exitErr == nil) -> PASS
//  3. Arena / export-size limit messages (e.g. con-ron "arena: expr constructor at capacity") -> NO_VERDICT_EXPORT_LIMIT
//  4. OOM / memory-allocation abort messages -> NO_VERDICT_OOM
//  5. Checker exit-2 feature declines (e.g. "declined: in-process model of ...: reflexive member") -> NO_VERDICT_UNSUPPORTED_FEATURE
//  6. Fail-closed default -> REJECT
func ClassifyKernelExecution(exitCode int, exitErr error, stderr string, exportBytes, maxExportBytes int64) KernelVerdict {
	if maxExportBytes > 0 && exportBytes > maxExportBytes {
		return KernelVerdictExportLimit
	}
	if exitErr == nil && exitCode == 0 {
		return KernelVerdictPass
	}

	errText := stderr
	if exitErr != nil {
		errText = stderr + " " + exitErr.Error()
	}
	low := strings.ToLower(errText)

	for _, tok := range []string{
		"arena: expr constructor at capacity",
		"expr constructor at capacity",
		"at capacity",
		"export size",
		"file too large",
		"exceeded maximum",
		"input too big",
		"payload too large",
	} {
		if strings.Contains(low, tok) {
			return KernelVerdictExportLimit
		}
	}

	for _, tok := range []string{
		"out of memory",
		"memory allocation",
		"cannot allocate",
		"oom",
		"bad_alloc",
		"stack overflow",
		"exit status 137",
		"signal: killed",
	} {
		if strings.Contains(low, tok) {
			return KernelVerdictNoVerdictOOM
		}
	}

	if strings.Contains(low, "sorryax") || strings.Contains(low, "unpermitted axiom") {
		return KernelVerdictReject
	}

	if exitCode == 2 {
		for _, tok := range []string{
			"declined:",
			"reflexive member",
			"in-process model",
			"unsupported",
		} {
			if strings.Contains(low, tok) {
				return KernelVerdictUnsupportedFeature
			}
		}
	}
	if strings.Contains(low, "declined: in-process model") || strings.Contains(low, "reflexive member") {
		return KernelVerdictUnsupportedFeature
	}

	return KernelVerdictReject
}

// EvaluateQuorum aggregates 5-state outcomes fail-closed under PG2-1.
func EvaluateQuorum(required int, outcomes []KernelExecutionOutcome) QuorumSummary {
	q := QuorumSummary{Required: required}
	for _, o := range outcomes {
		switch o.Verdict {
		case KernelVerdictPass:
			q.Passed++
		case KernelVerdictReject:
			q.Rejected++
		case KernelVerdictNoVerdictOOM:
			q.OOM++
		case KernelVerdictExportLimit:
			q.ExportLimit++
		case KernelVerdictUnsupportedFeature:
			q.Unsupported++
		default:
			q.Rejected++
		}
	}
	q.Sealed = required > 0 &&
		q.Passed >= required &&
		q.Rejected == 0 &&
		q.OOM == 0 &&
		q.ExportLimit == 0 &&
		q.Unsupported == 0
	return q
}

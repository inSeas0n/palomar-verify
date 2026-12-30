package palomar

import (
	"errors"
	"testing"
)

func TestClassifyKernelExecutionMITRealDeclines(t *testing.T) {
	// 1. Clean pass
	if got := ClassifyKernelExecution(0, nil, "", 1024, 0); got != KernelVerdictPass {
		t.Fatalf("expected PASS, got %s", got)
	}

	// 2. Real MIT con-ron v4.37.0-rc2 arena capacity decline (exit 2)
	conRonErr := errors.New("exit status 2")
	if got := ClassifyKernelExecution(2, conRonErr, "declined: arena: expr constructor at capacity", 99_700_000_000, 0); got != KernelVerdictExportLimit {
		t.Fatalf("expected NO_VERDICT_EXPORT_LIMIT for con-ron arena decline, got %s", got)
	}

	// 3. Real MIT con-leche/con-ron v4.36.0 reflexive inductive decline (exit 2)
	if got := ClassifyKernelExecution(2, conRonErr, "declined: in-process model of Hironaka.PrincCert: reflexive member", 1024, 0); got != KernelVerdictUnsupportedFeature {
		t.Fatalf("expected NO_VERDICT_UNSUPPORTED_FEATURE for reflexive decline, got %s", got)
	}

	// 4. Explicit byte-budget gate
	if got := ClassifyKernelExecution(0, nil, "", 1025, 1024); got != KernelVerdictExportLimit {
		t.Fatalf("expected NO_VERDICT_EXPORT_LIMIT when exportBytes > maxExportBytes, got %s", got)
	}

	// 5. OOM kill
	if got := ClassifyKernelExecution(137, errors.New("exit status 137"), "Cannot allocate memory", 1024, 0); got != KernelVerdictNoVerdictOOM {
		t.Fatalf("expected NO_VERDICT_OOM, got %s", got)
	}

	// 6. Genuine mathematical type mismatch & sorryAx decline remain fail-closed REJECT
	if got := ClassifyKernelExecution(1, errors.New("exit status 1"), "kernel type mismatch in Results.main", 1024, 0); got != KernelVerdictReject {
		t.Fatalf("expected REJECT on genuine type mismatch, got %s", got)
	}
	if got := ClassifyKernelExecution(2, conRonErr, "con-ron: declined: use of the sorryAx axiom in value of Foo", 1024, 0); got != KernelVerdictReject {
		t.Fatalf("expected REJECT on con-ron sorryAx decline, got %s", got)
	}
}

func TestEvaluateQuorumPG21FailClosed(t *testing.T) {
	allPass := []KernelExecutionOutcome{
		{Kernel: "leanchecker-paranoid", Verdict: KernelVerdictPass},
		{Kernel: "nanoda_bin", Verdict: KernelVerdictPass},
		{Kernel: "con-leche", Verdict: KernelVerdictPass},
		{Kernel: "con-ron", Verdict: KernelVerdictPass},
	}
	q := EvaluateQuorum(4, allPass)
	if !q.Sealed || q.Passed != 4 || q.Rejected != 0 {
		t.Fatalf("expected sealed quorum, got %+v", q)
	}

	// 3 pass + 1 NO_VERDICT_EXPORT_LIMIT must NEVER seal quorum (PG2-1)
	withArenaLimit := []KernelExecutionOutcome{
		{Kernel: "leanchecker-paranoid", Verdict: KernelVerdictPass},
		{Kernel: "nanoda_bin", Verdict: KernelVerdictPass},
		{Kernel: "con-leche", Verdict: KernelVerdictPass},
		{Kernel: "con-ron", Verdict: KernelVerdictExportLimit},
	}
	q2 := EvaluateQuorum(4, withArenaLimit)
	if q2.Sealed || q2.Passed != 3 || q2.ExportLimit != 1 || q2.Rejected != 0 {
		t.Fatalf("expected unsealed export-limit quorum, got %+v", q2)
	}

	// Mimalloc env formatting
	if env := MimallocEnv(0); len(env) != 0 {
		t.Fatalf("expected empty env for collect=0, got %v", env)
	}
	if env := MimallocEnv(1000000); len(env) != 1 || env[0] != "MIMALLOC_GENERIC_COLLECT=1000000" {
		t.Fatalf("unexpected MimallocEnv: %v", env)
	}
}

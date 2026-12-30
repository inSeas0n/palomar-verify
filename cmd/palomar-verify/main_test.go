package main

import (
	"testing"
)

func TestCLIVersionHelpAndExitCodes(t *testing.T) {
	if rc := run([]string{"version"}); rc != 0 {
		t.Fatalf("version expected rc=0, got %d", rc)
	}
	if rc := run([]string{"version", "--json"}); rc != 0 {
		t.Fatalf("version --json expected rc=0, got %d", rc)
	}
	if rc := run([]string{"--help"}); rc != 0 {
		t.Fatalf("--help expected rc=0, got %d", rc)
	}
	if rc := run([]string{"verify", "--help"}); rc != 0 {
		t.Fatalf("verify --help expected rc=0, got %d", rc)
	}
	if rc := run([]string{"self-test", "--help"}); rc != 0 {
		t.Fatalf("self-test --help expected rc=0, got %d", rc)
	}
	if rc := run([]string{}); rc != 2 {
		t.Fatalf("empty args expected rc=2, got %d", rc)
	}
	if rc := run([]string{"unknown-cmd"}); rc != 2 {
		t.Fatalf("unknown cmd expected rc=2, got %d", rc)
	}
	if rc := run([]string{"audit"}); rc != 2 {
		t.Fatalf("audit missing repo expected rc=2, got %d", rc)
	}
	if rc := run([]string{"audit", "--bogus-flag", "."}); rc != 2 {
		t.Fatalf("audit unknown flag expected rc=2, got %d", rc)
	}
	if rc := run([]string{"audit", "--z3=invalid", "."}); rc != 2 {
		t.Fatalf("audit invalid --z3 expected rc=2, got %d", rc)
	}
	if rc := run([]string{"verify", "--kernels", "bogus"}); rc != 2 {
		t.Fatalf("verify invalid --kernels expected rc=2, got %d", rc)
	}
	if rc := run([]string{"verify", "--z3", "bogus"}); rc != 2 {
		t.Fatalf("verify invalid --z3 expected rc=2, got %d", rc)
	}
	if rc := run([]string{"verify", "--repo", ".", "extra-pos"}); rc != 2 {
		t.Fatalf("verify --repo + positional expected rc=2, got %d", rc)
	}
	if rc := run([]string{"self-test", "--bogus"}); rc != 2 {
		t.Fatalf("self-test unknown flag expected rc=2, got %d", rc)
	}
	if rc := run([]string{"verify", "--repo", "nonexistent-dir-palomar-test-xyz"}); rc != 1 {
		t.Fatalf("verify nonexistent dir expected fail-closed rc=1, got %d", rc)
	}
	if rc := run([]string{"keygen"}); rc != 2 {
		t.Fatalf("keygen missing --out expected rc=2, got %d", rc)
	}
	if rc := run([]string{"attest"}); rc != 2 {
		t.Fatalf("attest missing keys expected rc=2, got %d", rc)
	}
	if rc := run([]string{"verify-attestation"}); rc != 2 {
		t.Fatalf("verify-attestation missing args expected rc=2, got %d", rc)
	}
}

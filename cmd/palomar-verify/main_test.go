package main

import (
	"testing"
)

func TestCLIVersionAndHelp(t *testing.T) {
	if rc := run([]string{"version"}); rc != 0 {
		t.Fatalf("version expected rc=0, got %d", rc)
	}
	if rc := run([]string{"version", "--json"}); rc != 0 {
		t.Fatalf("version --json expected rc=0, got %d", rc)
	}
	if rc := run([]string{"--help"}); rc != 0 {
		t.Fatalf("--help expected rc=0, got %d", rc)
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
}

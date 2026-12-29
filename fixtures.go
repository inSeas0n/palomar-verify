package palomarverify

import "embed"

// FixturesFS embeds the independent Pure-Init Lean 4.37.0 MiniMerkle third-party
// fixture and the 9/9 live K6/K7/K8 escape and vacuity fixtures for hermetic
// `palomar-verify self-test` execution from any working directory.
//
//go:embed testdata/third_party_fixture testdata/escapes_k6_k7_k8
var FixturesFS embed.FS

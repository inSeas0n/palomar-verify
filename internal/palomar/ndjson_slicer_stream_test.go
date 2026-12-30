package palomar

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestRank1IndexMultiWordBoundaries(t *testing.T) {
	// Test across word boundaries: 0, 1, 63, 64, 65, 127, 128, 191, 192, 200.
	setBits := []int{0, 1, 5, 63, 64, 65, 127, 128, 191, 192, 200}
	bs := newBitset(205)
	for _, id := range setBits {
		bs.set(id)
	}
	ri := BuildRank1Index(bs)
	if ri.Total() != len(setBits) {
		t.Fatalf("expected total=%d, got %d", len(setBits), ri.Total())
	}
	// Verify strict monotonicity and dense bijection {0..len(setBits)-1} on kept IDs.
	for wantRank, id := range setBits {
		got := ri.Rank1(id)
		if got != wantRank {
			t.Fatalf("Rank1(%d) = %d, want %d", id, got, wantRank)
		}
	}
	// Verify non-kept positions match prefix count.
	if got := ri.Rank1(62); got != 3 {
		t.Fatalf("Rank1(62) = %d, want 3", got)
	}
	if got := ri.Rank1(126); got != 6 {
		t.Fatalf("Rank1(126) = %d, want 6", got)
	}
	if got := ri.Rank1(205); got != len(setBits) {
		t.Fatalf("Rank1(205) = %d, want %d", got, len(setBits))
	}
}

func TestScanFileReverseChunkBoundaries(t *testing.T) {
	cases := []struct {
		name  string
		input string
		want  []string
	}{
		{
			name:  "trailing_lf",
			input: "line0\nline1\nline2\nline3\n",
			want:  []string{"line3", "line2", "line1", "line0"},
		},
		{
			name:  "no_trailing_lf",
			input: "alpha\nbeta\ngamma",
			want:  []string{"gamma", "beta", "alpha"},
		},
		{
			name:  "crlf_and_blanks",
			input: "one\r\n\r\ntwo\r\nthree\r\n",
			want:  []string{"three", "two", "one"},
		},
		{
			name:  "long_line_spanning_multiple_chunks",
			input: "head\n" + strings.Repeat("x", 300) + "\ntail\n",
			want:  []string{"tail", strings.Repeat("x", 300), "head"},
		},
	}

	tmp := t.TempDir()
	for _, tc := range cases {
		p := filepath.Join(tmp, tc.name+".txt")
		if err := os.WriteFile(p, []byte(tc.input), 0o644); err != nil {
			t.Fatal(err)
		}
		for _, chunkSz := range []int{1, 4, 7, 16, 64, 4096} {
			f, err := os.Open(p)
			if err != nil {
				t.Fatal(err)
			}
			var got []string
			err = scanFileReverse(f, int64(len(tc.input)), chunkSz, func(line []byte) error {
				got = append(got, string(line))
				return nil
			})
			_ = f.Close()
			if err != nil {
				t.Fatalf("%s chunk=%d: %v", tc.name, chunkSz, err)
			}
			if len(got) != len(tc.want) {
				t.Fatalf("%s chunk=%d: got %d lines %q, want %d lines %q", tc.name, chunkSz, len(got), got, len(tc.want), tc.want)
			}
			for i := range tc.want {
				if got[i] != tc.want[i] {
					t.Fatalf("%s chunk=%d line[%d]: got %q want %q", tc.name, chunkSz, i, got[i], tc.want[i])
				}
			}
		}
	}
}

func TestSliceNDJSONExportStreamingBitExactParityAllConstructs(t *testing.T) {
	// Rich fixture covering EVERY lean4export v3.1.0 record kind:
	// - multi-target selection + comparator.json
	// - mutual def back-edge (MutA references MutB which appears LATER in file!)
	// - mutual inductive (types + ctors + recs + recursor rules)
	// - quotient package (Quot + Quot.mk + Quot.lift + Quot.ind, where Quot appears before Quot.mk/lift/ind)
	// - Nat/String literals (natVal + strVal with HTML-escaped <>& and JSON escapes)
	// - mdata, lam, forallE, letE, proj, bvar, sort, const, app, max, imax, succ, param, num name
	// - alternate JSON key ordering ({"in":..., "str":...} vs {"str":..., "in":...})
	// - unrelated Drop.* namespace + dead levels/exprs/inductive to prune
	lines := []string{
		`{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"githash":"deadbeef","version":"4.37.0"},"format":{"version":"3.1.0"}}}`,
		// Names (mixed key orders, numeric segment, HTML chars)
		`{"in":1,"str":{"pre":0,"str":"Drop"}}`,
		`{"str":{"pre":1,"str":"dead"},"in":2}`,
		`{"str":{"pre":0,"str":"Nat"},"in":3}`,
		`{"str":{"pre":3,"str":"zero"},"in":4}`,
		`{"str":{"pre":3,"str":"rec"},"in":5}`,
		`{"str":{"pre":0,"str":"String"},"in":6}`,
		`{"str":{"pre":0,"str":"Quot"},"in":7}`,
		`{"str":{"pre":7,"str":"mk"},"in":8}`,
		`{"str":{"pre":7,"str":"lift"},"in":9}`,
		`{"str":{"pre":7,"str":"ind"},"in":10}`,
		`{"str":{"pre":0,"str":"MutA"},"in":11}`,
		`{"str":{"pre":0,"str":"MutB"},"in":12}`,
		`{"str":{"pre":0,"str":"Box"},"in":13}`,
		`{"str":{"pre":13,"str":"mk"},"in":14}`,
		`{"str":{"pre":13,"str":"rec"},"in":15}`,
		`{"str":{"pre":0,"str":"u"},"in":16}`,
		`{"str":{"pre":0,"str":"v"},"in":17}`,
		`{"str":{"pre":0,"str":"unusedLvl"},"in":18}`,
		`{"num":{"pre":11,"i":1},"in":19}`,
		`{"str":{"pre":0,"str":"Target<A&B>"},"in":20}`,
		`{"str":{"pre":0,"str":"Target2"},"in":21}`,
		`{"str":{"pre":0,"str":"x"},"in":22}`,
		// Levels (mixed key orders)
		`{"il":1,"param":16}`,
		`{"param":17,"il":2}`,
		`{"param":18,"il":3}`,
		`{"succ":1,"il":4}`,
		`{"max":[1,2],"il":5}`,
		`{"imax":[4,5],"il":6}`,
		`{"succ":3,"il":7}`,
		// Exprs (every constructor kind!)
		`{"ie":0,"sort":0}`,
		`{"sort":6,"ie":1}`,
		`{"sort":7,"ie":2}`, // dead (Drop only)
		`{"bvar":0,"ie":3}`,
		`{"const":{"name":3,"us":[]},"ie":4}`,
		`{"const":{"name":6,"us":[]},"ie":5}`,
		`{"const":{"name":7,"us":[1]},"ie":6}`,
		`{"const":{"name":12,"us":[]},"ie":7}`, // MutB ref
		`{"const":{"name":11,"us":[]},"ie":8}`, // MutA ref
		`{"natVal":"42","ie":9}`,
		`{"strVal":"hello <world> & \"lean\"","ie":10}`,
		`{"app":{"fn":8,"arg":9},"ie":11}`,
		`{"lam":{"name":22,"type":4,"body":3,"binderInfo":"default"},"ie":12}`,
		`{"forallE":{"name":22,"type":4,"body":0,"binderInfo":"implicit"},"ie":13}`,
		`{"letE":{"name":22,"type":4,"value":9,"body":10,"nondep":false},"ie":14}`,
		`{"proj":{"typeName":13,"idx":0,"struct":14},"ie":15}`,
		`{"mdata":{"expr":15,"data":{"trace":"<ok>"}},"ie":16}`,
		`{"app":{"fn":16,"arg":6},"ie":17}`,
		`{"app":{"fn":17,"arg":11},"ie":18}`,
		`{"app":{"fn":12,"arg":13},"ie":19}`,
		`{"const":{"name":2,"us":[]},"ie":20}`, // dead
		// Declarations:
		// Dead Drop.dead
		`{"axiom":{"name":2,"levelParams":[18],"type":2,"isUnsafe":false}}`,
		// Nat inductive
		`{"inductive":{"types":[{"name":3,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[3],"ctors":[4],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":4,"levelParams":[],"type":4,"induct":3,"cidx":0,"numParams":0,"numFields":0,"isUnsafe":false}],"recs":[{"name":5,"levelParams":[],"type":0,"all":[3],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":4,"nfields":0,"rhs":3}],"k":false,"isUnsafe":false}]}}`,
		// String axiom
		`{"axiom":{"name":6,"levelParams":[],"type":0,"isUnsafe":false}}`,
		// Box inductive (referenced via proj!)
		`{"inductive":{"types":[{"name":13,"levelParams":[],"type":0,"numParams":0,"numIndices":0,"all":[13],"ctors":[14],"numNested":0,"isRec":false,"isUnsafe":false,"isReflexive":false}],"ctors":[{"name":14,"levelParams":[],"type":4,"induct":13,"cidx":0,"numParams":0,"numFields":1,"isUnsafe":false}],"recs":[{"name":15,"levelParams":[],"type":0,"all":[13],"numParams":0,"numIndices":0,"numMotives":1,"numMinors":1,"rules":[{"ctor":14,"nfields":1,"rhs":3}],"k":false,"isUnsafe":false}]}}`,
		// Quot package (Quot appears BEFORE Quot.mk, Quot.lift, Quot.ind -> tests reverse back-edge fixpoint!)
		`{"quot":{"name":7,"levelParams":[16],"type":0,"kind":"type"}}`,
		`{"quot":{"name":8,"levelParams":[16],"type":0,"kind":"ctor"}}`,
		`{"quot":{"name":9,"levelParams":[16,17],"type":1,"kind":"lift"}}`,
		`{"quot":{"name":10,"levelParams":[16],"type":0,"kind":"ind"}}`,
		// Mutual defs: MutA appears BEFORE MutB and depends on MutB via all + value (tests back-edge fixpoint!)
		`{"def":{"name":11,"levelParams":[],"type":4,"value":7,"hints":"opaque","safety":"safe","all":[11,12]}}`,
		`{"opaque":{"name":12,"levelParams":[],"type":4,"value":19,"isUnsafe":false,"all":[11,12]}}`,
		// Targets
		`{"thm":{"name":20,"levelParams":[16,17],"type":1,"value":18,"all":[20]}}`,
		`{"thm":{"name":21,"levelParams":[],"type":0,"value":9,"all":[21]}}`,
	}

	tmp := t.TempDir()
	inPath := filepath.Join(tmp, "rich.ndjson")
	memOut := filepath.Join(tmp, "mem.ndjson")
	streamOut := filepath.Join(tmp, "stream.ndjson")
	compPath := filepath.Join(tmp, "comparator.json")

	if err := os.WriteFile(inPath, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(compPath, []byte(`{"theorem_names":["Target2"]}`), 0o644); err != nil {
		t.Fatal(err)
	}

	memRep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:      inPath,
		OutputPath:     memOut,
		Targets:        []string{"Target<A&B>"},
		ComparatorPath: compPath,
		ForceInMemory:  true,
	})
	if !memRep.OK {
		t.Fatalf("in-memory reference slicer failed: %+v", memRep)
	}

	streamRep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:      inPath,
		OutputPath:     streamOut,
		Targets:        []string{"Target<A&B>"},
		ComparatorPath: compPath,
		Streaming:      true,
	})
	if !streamRep.OK || !streamRep.StreamingMode {
		t.Fatalf("streaming slicer failed: %+v", streamRep)
	}
	if streamRep.PassesExecuted < 4 {
		t.Fatalf("expected >=4 passes due to mutual/quot back-edges, got %d", streamRep.PassesExecuted)
	}
	if streamRep.PeakRSSBytes == 0 {
		t.Fatalf("expected non-zero PeakRSSBytes")
	}

	if memRep.OutputSHA256 != streamRep.OutputSHA256 {
		memBytes, _ := os.ReadFile(memOut)
		stBytes, _ := os.ReadFile(streamOut)
		t.Fatalf("BIT-EXACT PARITY MISMATCH:\nmemSHA   =%s (lines=%d decls=%d names=%d lvls=%d exprs=%d)\nstreamSHA=%s (lines=%d decls=%d names=%d lvls=%d exprs=%d)\n--- MEM ---\n%s\n--- STREAM ---\n%s",
			memRep.OutputSHA256, memRep.OutputLines, memRep.SlicedDecls, memRep.SlicedNames, memRep.SlicedLevels, memRep.SlicedExprs,
			streamRep.OutputSHA256, streamRep.OutputLines, streamRep.SlicedDecls, streamRep.SlicedNames, streamRep.SlicedLevels, streamRep.SlicedExprs,
			string(memBytes), string(stBytes))
	}

	memBytes, err := os.ReadFile(memOut)
	if err != nil {
		t.Fatal(err)
	}
	streamBytes, err := os.ReadFile(streamOut)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(memBytes, streamBytes) {
		t.Fatalf("output files differ byte-for-byte despite equal SHA?!")
	}
	if bytes.Contains(streamBytes, []byte(`"Drop"`)) || bytes.Contains(streamBytes, []byte(`"unusedLvl"`)) {
		t.Fatalf("sliced output leaked unrelated symbols:\n%s", string(streamBytes))
	}
	// Verify all 4 Quot decls and both MutA/MutB were pulled in!
	for _, wantTok := range []string{`"Quot"`, `"mk"`, `"lift"`, `"ind"`, `"MutA"`, `"MutB"`, `"Nat"`, `"String"`, `"Box"`} {
		if !bytes.Contains(streamBytes, []byte(wantTok)) {
			t.Fatalf("sliced output missing expected dependency %s:\n%s", wantTok, string(streamBytes))
		}
	}
	if memRep.SlicedDecls != streamRep.SlicedDecls ||
		memRep.SlicedNames != streamRep.SlicedNames ||
		memRep.SlicedLevels != streamRep.SlicedLevels ||
		memRep.SlicedExprs != streamRep.SlicedExprs ||
		memRep.OutputLines != streamRep.OutputLines ||
		memRep.OutputBytes != streamRep.OutputBytes {
		t.Fatalf("report metric mismatch:\nmem   =%+v\nstream=%+v", memRep, streamRep)
	}
}

func TestSliceNDJSONExportStreamingBudgetAndMissingTarget(t *testing.T) {
	tmp := t.TempDir()
	inPath := filepath.Join(tmp, "chain.ndjson")
	outPath := filepath.Join(tmp, "slice.ndjson")

	var b strings.Builder
	b.WriteString(`{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"githash":"abc","version":"4.37.0"},"format":{"version":"3.1.0"}}}` + "\n")
	b.WriteString(`{"str":{"pre":0,"str":"Chain"},"in":1}` + "\n")
	b.WriteString(`{"sort":0,"ie":0}` + "\n")
	for i := 1; i < 500; i++ {
		fmt.Fprintf(&b, `{"app":{"fn":%d,"arg":0},"ie":%d}`+"\n", i-1, i)
	}
	fmt.Fprintf(&b, `{"thm":{"name":1,"levelParams":[],"type":0,"value":499,"all":[1]}}`+"\n")
	if err := os.WriteFile(inPath, []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}

	failBudget := SliceNDJSONExportStreaming(NDJSONSliceOptions{
		InputPath:     inPath,
		OutputPath:    outPath,
		Targets:       []string{"Chain"},
		MaxExprBudget: 100,
	})
	if failBudget.OK || failBudget.WithinArenaBudget || !strings.Contains(strings.Join(failBudget.Violations, " "), "EXCEEDS_CON_RON_ARENA_BUDGET") {
		t.Fatalf("expected EXCEEDS_CON_RON_ARENA_BUDGET failure, got %+v", failBudget)
	}

	failMissing := SliceNDJSONExportStreaming(NDJSONSliceOptions{
		InputPath:  inPath,
		OutputPath: outPath,
		Targets:    []string{"Missing.Decl"},
	})
	if failMissing.OK || len(failMissing.TargetsMissing) != 1 {
		t.Fatalf("expected missing target failure, got %+v", failMissing)
	}
}

func TestStreamingSlicerRealLean437FourKernelRoundTrip(t *testing.T) {
	prefix, err := ResolveLeanToolchainPrefix("leanprover/lean4:v4.37.0")
	if err != nil {
		t.Skipf("Lean 4.37.0 toolchain unavailable: %v", err)
	}
	binDir := filepath.Join(prefix, "bin")
	leanExportExe, ok := ResolveKernelBin("", binDir, "leanexport")
	if !ok {
		t.Skip("leanexport unavailable")
	}
	for _, k := range []string{"leanchecker-paranoid", "nanoda_bin", "con-leche", "con-ron"} {
		if _, has := ResolveKernelBin("", binDir, k); !has {
			t.Skipf("external kernel %s unavailable", k)
		}
	}

	tmp := t.TempDir()
	// Copy MiniMerkle fixture into isolated temp dir and compile with Lean 4.37.0
	srcFixture := filepath.Join("..", "..", "testdata", "third_party_fixture")
	if _, stErr := os.Stat(filepath.Join(srcFixture, "Challenge.lean")); stErr != nil {
		t.Skipf("third_party_fixture not found relative to package dir: %v", stErr)
	}
	err = filepath.WalkDir(srcFixture, func(p string, d os.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		if d.IsDir() && (d.Name() == ".lake" || d.Name() == ".git") {
			return filepath.SkipDir
		}
		rel, _ := filepath.Rel(srcFixture, p)
		dst := filepath.Join(tmp, rel)
		if d.IsDir() {
			return os.MkdirAll(dst, 0o755)
		}
		raw, rErr := os.ReadFile(p)
		if rErr != nil {
			return rErr
		}
		return os.WriteFile(dst, raw, 0o644)
	})
	if err != nil {
		t.Fatal(err)
	}

	ctx := context.Background()
	if err := runLakeBuildDir(ctx, tmp); err != nil {
		t.Fatalf("lake build MiniMerkle failed: %v", err)
	}

	// Export full Challenge module via real leanexport.exe
	fullNDJSON := filepath.Join(tmp, "full_challenge.ndjson")
	outFile, err := os.Create(fullNDJSON)
	if err != nil {
		t.Fatal(err)
	}
	leanPath := buildLakeLeanPath(tmp, prefix)
	cctx, cancel := context.WithTimeout(ctx, 60*time.Second)
	defer cancel()
	cmd := exec.CommandContext(cctx, leanExportExe, "Challenge", "--",
		"challenge_domain_tags_disjoint",
		"challenge_verify_inclusion_sound",
		"challenge_nonvac_valid_claim_witness",
	)
	cmd.Dir = tmp
	cmd.Env = append(os.Environ(), "LEAN_PATH="+leanPath, "ELAN_NO_UPDATE=1", "CUDA_VISIBLE_DEVICES=-1")
	cmd.Stdout = outFile
	var errBuf bytes.Buffer
	cmd.Stderr = &errBuf
	runErr := cmd.Run()
	_ = outFile.Close()
	if runErr != nil {
		t.Fatalf("leanexport failed: %v (%s)", runErr, errBuf.String())
	}

	// Slice single target with BOTH in-memory reference and streaming 3-pass rank1 engine
	memSlice := filepath.Join(tmp, "slice_mem.ndjson")
	streamSlice := filepath.Join(tmp, "slice_stream.ndjson")

	memRep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:     fullNDJSON,
		OutputPath:    memSlice,
		Targets:       []string{"challenge_verify_inclusion_sound"},
		ForceInMemory: true,
	})
	if !memRep.OK {
		t.Fatalf("in-memory slice failed: %+v", memRep)
	}
	streamRep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:  fullNDJSON,
		OutputPath: streamSlice,
		Targets:    []string{"challenge_verify_inclusion_sound"},
		Streaming:  true,
	})
	if !streamRep.OK || !streamRep.StreamingMode {
		t.Fatalf("streaming slice failed: %+v", streamRep)
	}
	if memRep.OutputSHA256 != streamRep.OutputSHA256 {
		t.Fatalf("real Lean 4.37.0 export SHA mismatch: mem=%s vs stream=%s", memRep.OutputSHA256, streamRep.OutputSHA256)
	}
	if streamRep.SlicedExprs >= streamRep.TotalExprs {
		t.Fatalf("expected streaming slice to prune unrelated theorems: sliced=%d total=%d", streamRep.SlicedExprs, streamRep.TotalExprs)
	}

	// Replay the streaming-sliced NDJSON through ALL 4 external kernels with MIMALLOC_GENERIC_COLLECT=1000000!
	replayRep := ReplayExport(ctx, ReplayExportOptions{
		SolutionExportPath:     streamSlice,
		KernelBinDir:           binDir,
		MimallocGenericCollect: 1000000,
		StripHostPaths:         true,
	})
	if !replayRep.OK || replayRep.Verdict != "PASS" || !replayRep.Quorum.Sealed || replayRep.Quorum.Passed != 4 {
		t.Fatalf("expected 4/4 external kernels PASS on streaming slice, got %+v", replayRep)
	}
}

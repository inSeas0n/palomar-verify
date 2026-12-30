package palomar

import (
	"bufio"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestSliceNDJSONExportPrunesUnrelatedConeAndReindexesMonotonically(t *testing.T) {
	tmp := t.TempDir()
	inPath := filepath.Join(tmp, "full.ndjson")
	outPath := filepath.Join(tmp, "slice.ndjson")

	// Minimal valid v3.1.0 NDJSON with two independent theorems: Keep.thm (uses Keep.ax)
	// and Drop.thm (uses Drop.ax + extra unused level/expr/names).
	lines := []string{
		`{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"githash":"abc","version":"4.37.0"},"format":{"version":"3.1.0"}}}`,
		`{"str":{"pre":0,"str":"Drop"},"in":1}`,
		`{"str":{"pre":1,"str":"ax"},"in":2}`,
		`{"str":{"pre":1,"str":"thm"},"in":3}`,
		`{"str":{"pre":0,"str":"Keep"},"in":4}`,
		`{"str":{"pre":4,"str":"ax"},"in":5}`,
		`{"str":{"pre":4,"str":"thm"},"in":6}`,
		`{"str":{"pre":0,"str":"u"},"in":7}`,
		`{"param":7,"il":1}`,
		`{"succ":1,"il":2}`,
		`{"sort":0,"ie":0}`,
		`{"const":{"name":2,"us":[]},"ie":1}`,
		`{"const":{"name":5,"us":[]},"ie":2}`,
		`{"sort":2,"ie":3}`,
		`{"axiom":{"name":2,"levelParams":[],"type":0,"isUnsafe":false}}`,
		`{"thm":{"name":3,"levelParams":[],"type":0,"value":1,"all":[3]}}`,
		`{"axiom":{"name":5,"levelParams":[],"type":0,"isUnsafe":false}}`,
		`{"thm":{"name":6,"levelParams":[],"type":0,"value":2,"all":[6]}}`,
	}
	if err := os.WriteFile(inPath, []byte(strings.Join(lines, "\n")+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	rep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:     inPath,
		OutputPath:    outPath,
		Targets:       []string{"Keep.thm"},
		MaxExprBudget: 100,
	})
	if !rep.OK || rep.Verdict != "PASS" {
		t.Fatalf("expected PASS slice report, got %+v", rep)
	}
	if rep.SlicedDecls != 2 {
		t.Fatalf("expected 2 decls (Keep.ax + Keep.thm), got %d", rep.SlicedDecls)
	}
	if rep.SlicedNames != 3 {
		t.Fatalf("expected 3 names (Keep, Keep.ax, Keep.thm), got %d", rep.SlicedNames)
	}
	if rep.SlicedLevels != 0 {
		t.Fatalf("expected 0 levels (Drop's u/succ pruned), got %d", rep.SlicedLevels)
	}
	if rep.SlicedExprs != 2 {
		t.Fatalf("expected 2 exprs (sort 0 + const Keep.ax), got %d", rep.SlicedExprs)
	}
	if rep.OutputSHA256 == "" {
		t.Fatalf("expected non-empty OutputSHA256")
	}

	// Verify dense monotone re-indexing and zero references to "Drop".
	raw, err := os.ReadFile(outPath)
	if err != nil {
		t.Fatal(err)
	}
	if strings.Contains(string(raw), `"Drop"`) {
		t.Fatalf("sliced output leaked Drop namespace:\n%s", string(raw))
	}

	// Verify every emitted `in` is 1,2,3 and `ie` is 0,1 in strictly increasing order.
	sc := bufio.NewScanner(strings.NewReader(string(raw)))
	wantIn := 1
	wantIe := 0
	for sc.Scan() {
		var rec ndLine
		if err := json.Unmarshal(sc.Bytes(), &rec); err != nil {
			t.Fatalf("invalid emitted JSON: %v", err)
		}
		if rec.In != nil {
			if *rec.In != wantIn {
				t.Fatalf("non-dense name id: got %d want %d", *rec.In, wantIn)
			}
			wantIn++
		}
		if rec.Ie != nil {
			if *rec.Ie != wantIe {
				t.Fatalf("non-dense expr id: got %d want %d", *rec.Ie, wantIe)
			}
			wantIe++
		}
	}
}

func TestSliceNDJSONExportEnforcesArenaBudgetAndMissingTargets(t *testing.T) {
	tmp := t.TempDir()
	inPath := filepath.Join(tmp, "budget.ndjson")
	outPath := filepath.Join(tmp, "out.ndjson")

	// Build a 10,000-expr chain (stress + budget test)
	var b strings.Builder
	b.WriteString(`{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"lean":{"githash":"abc","version":"4.37.0"},"format":{"version":"3.1.0"}}}` + "\n")
	b.WriteString(`{"str":{"pre":0,"str":"Chain"},"in":1}` + "\n")
	b.WriteString(`{"sort":0,"ie":0}` + "\n")
	const nExpr = 5000
	for i := 1; i < nExpr; i++ {
		fmt.Fprintf(&b, `{"app":{"fn":%d,"arg":0},"ie":%d}`+"\n", i-1, i)
	}
	fmt.Fprintf(&b, `{"thm":{"name":1,"levelParams":[],"type":0,"value":%d,"all":[1]}}`+"\n", nExpr-1)
	if err := os.WriteFile(inPath, []byte(b.String()), 0o644); err != nil {
		t.Fatal(err)
	}

	// Hard-negative 1: arena budget violation fails closed (PG2-3)
	failBudget := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:     inPath,
		OutputPath:    outPath,
		Targets:       []string{"Chain"},
		MaxExprBudget: 1000,
	})
	if failBudget.OK || failBudget.WithinArenaBudget {
		t.Fatalf("expected arena budget rejection, got %+v", failBudget)
	}

	// Hard-negative 2: missing target fails closed
	failMissing := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:  inPath,
		OutputPath: outPath,
		Targets:    []string{"Does.Not.Exist"},
	})
	if failMissing.OK || len(failMissing.TargetsMissing) != 1 {
		t.Fatalf("expected missing target failure, got %+v", failMissing)
	}

	// Positive: exact full chain passes within budget
	passRep := SliceNDJSONExport(NDJSONSliceOptions{
		InputPath:     inPath,
		OutputPath:    outPath,
		Targets:       []string{"Chain"},
		MaxExprBudget: 10000,
	})
	if !passRep.OK || passRep.SlicedExprs != nExpr {
		t.Fatalf("expected PASS with %d exprs, got %+v", nExpr, passRep)
	}
}

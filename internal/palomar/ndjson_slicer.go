package palomar

import (
	"bufio"
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

// NDJSONSliceOptions configures dependency-cone slicing over a Lean 4
// `lean4export` NDJSON (format v3.1.0) export file.
type NDJSONSliceOptions struct {
	InputPath      string
	OutputPath     string
	Targets        []string
	ComparatorPath string // optional comparator.json whose theorem_names/theorems are added to Targets
	MaxExprBudget  int    // 0 = unlimited; non-zero fails closed if sliced expr count exceeds budget
	Streaming      bool   // force 3-pass reverse-scan rank1 streaming engine (auto-enabled for regular files >= 16 MiB)
	ForceInMemory  bool   // force in-memory reference slicer (used for differential parity tests)
}

// NDJSONSliceReport summarizes the deterministic result of SliceNDJSONExport.
type NDJSONSliceReport struct {
	OK                bool     `json:"ok"`
	Verdict           string   `json:"verdict"` // PASS | FAIL
	Version           string   `json:"version"`
	StreamingMode     bool     `json:"streaming_mode,omitempty"`
	PassesExecuted    int      `json:"passes_executed,omitempty"`
	PeakRSSBytes      uint64   `json:"peak_rss_bytes,omitempty"`
	InputBytes        int64    `json:"input_bytes"`
	OutputBytes       int64    `json:"output_bytes"`
	InputLines        int      `json:"input_lines"`
	OutputLines       int      `json:"output_lines"`
	TotalDecls        int      `json:"total_decls"`
	SlicedDecls       int      `json:"sliced_decls"`
	TotalNames        int      `json:"total_names"`
	SlicedNames       int      `json:"sliced_names"`
	TotalLevels       int      `json:"total_levels"`
	SlicedLevels      int      `json:"sliced_levels"`
	TotalExprs        int      `json:"total_exprs"`
	SlicedExprs       int      `json:"sliced_exprs"`
	MaxExprBudget     int      `json:"max_expr_budget,omitempty"`
	WithinArenaBudget bool     `json:"within_arena_budget"`
	TargetsRequested  []string `json:"targets_requested"`
	TargetsResolved   []string `json:"targets_resolved"`
	TargetsMissing    []string `json:"targets_missing,omitempty"`
	OutputSHA256      string   `json:"output_sha256,omitempty"`
	Violations        []string `json:"violations"`
}

// ReplayExportOptions configures direct multi-kernel replay over exported NDJSON files.
type ReplayExportOptions struct {
	SolutionExportPath          string
	ChallengeExportPath         string
	KernelBinDir                string
	AllowMissingExternalKernels bool
	MimallocGenericCollect      int
	MaxExportBytes              int64
	TimeoutSec                  int
	StripHostPaths              bool
}

// ReplayExportReport summarizes direct multi-kernel NDJSON replay with 5-state attribution.
type ReplayExportReport struct {
	OK              bool                     `json:"ok"`
	Verdict         string                   `json:"verdict"` // PASS | FAIL | NO_VERDICT
	Version         string                   `json:"version"`
	SolutionBytes   int64                    `json:"solution_bytes"`
	SolutionSHA256  string                   `json:"solution_sha256,omitempty"`
	ChallengeBytes  int64                    `json:"challenge_bytes,omitempty"`
	ChallengeSHA256 string                   `json:"challenge_sha256,omitempty"`
	MimallocCollect int                      `json:"mimalloc_generic_collect,omitempty"`
	Quorum          QuorumSummary            `json:"quorum"`
	Outcomes        []KernelExecutionOutcome `json:"outcomes"`
	KernelsPassed   []string                 `json:"kernels_passed"`
	KernelsSkipped  []string                 `json:"kernels_skipped,omitempty"`
	Violations      []string                 `json:"violations"`
	DurationMs      int64                    `json:"duration_ms,omitempty"`
}

// compact bitset backed by []uint64 (1 bit per ID; 1.7B IDs ~= 212 MiB).
type bitset struct {
	words []uint64
}

func newBitset(maxID int) *bitset {
	if maxID < 0 {
		maxID = 0
	}
	return &bitset{words: make([]uint64, (maxID>>6)+1)}
}

func (b *bitset) set(id int) bool {
	if id < 0 {
		return false
	}
	w := id >> 6
	if w >= len(b.words) {
		grow := make([]uint64, w+1)
		copy(grow, b.words)
		b.words = grow
	}
	mask := uint64(1) << uint(id&63)
	if (b.words[w] & mask) != 0 {
		return false
	}
	b.words[w] |= mask
	return true
}

func (b *bitset) has(id int) bool {
	if id < 0 {
		return false
	}
	w := id >> 6
	if w >= len(b.words) {
		return false
	}
	return (b.words[w] & (uint64(1) << uint(id&63))) != 0
}

type nameNode struct {
	parent int
	isNum  bool
	strVal string
	numVal int64
}

type levelNode struct {
	kind uint8 // 1=succ, 2=max, 3=imax, 4=param
	a, b int
}

type exprNode struct {
	kind      uint8 // 1=bvar,2=sort,3=const,4=app,5=lam,6=forallE,7=letE,8=proj,9=natVal,10=strVal,11=mdata
	nameRef   int   // in-ID for const/lam/forallE/letE/proj (const & proj also trigger decl lookup!)
	levelRef  int   // il-ID for sort
	us        []int // il-IDs for const
	exprRefs  []int // ie-IDs referenced
	triggersD bool  // true for const & proj (nameRef names a declaration)
}

type declMeta struct {
	lineIdx   int
	kind      string // axiom | def | opaque | thm | quot | inductive
	names     []int  // all declaration names introduced by this line
	nameRefs  []int  // in-IDs referenced directly (name, levelParams, all, ctors, induct, rule ctors)
	exprRefs  []int  // ie-IDs referenced directly (type, value, rule rhs)
	constDeps []int  // declaration name in-IDs referenced (all, induct, ctor)
}

// NDJSON wire structs matching lean4export format v3.1.0.
type ndNameStr struct {
	Pre int    `json:"pre"`
	Str string `json:"str"`
}

type ndNameNum struct {
	Pre int   `json:"pre"`
	I   int64 `json:"i"`
}

type ndExprConst struct {
	Name int   `json:"name"`
	Us   []int `json:"us"`
}

type ndExprApp struct {
	Fn  int `json:"fn"`
	Arg int `json:"arg"`
}

type ndExprBinder struct {
	Name       int    `json:"name"`
	Type       int    `json:"type"`
	Body       int    `json:"body"`
	BinderInfo string `json:"binderInfo"`
}

type ndExprLet struct {
	Name   int  `json:"name"`
	Type   int  `json:"type"`
	Value  int  `json:"value"`
	Body   int  `json:"body"`
	Nondep bool `json:"nondep"`
}

type ndExprProj struct {
	TypeName int `json:"typeName"`
	Idx      int `json:"idx"`
	Struct   int `json:"struct"`
}

type ndExprMData struct {
	Expr int             `json:"expr"`
	Data json.RawMessage `json:"data"`
}

type ndAxiom struct {
	Name        int   `json:"name"`
	LevelParams []int `json:"levelParams"`
	Type        int   `json:"type"`
	IsUnsafe    bool  `json:"isUnsafe"`
}

type ndDef struct {
	Name        int             `json:"name"`
	LevelParams []int           `json:"levelParams"`
	Type        int             `json:"type"`
	Value       int             `json:"value"`
	Hints       json.RawMessage `json:"hints"`
	Safety      string          `json:"safety"`
	All         []int           `json:"all"`
}

type ndOpaque struct {
	Name        int   `json:"name"`
	LevelParams []int `json:"levelParams"`
	Type        int   `json:"type"`
	Value       int   `json:"value"`
	IsUnsafe    bool  `json:"isUnsafe"`
	All         []int `json:"all"`
}

type ndThm struct {
	Name        int   `json:"name"`
	LevelParams []int `json:"levelParams"`
	Type        int   `json:"type"`
	Value       int   `json:"value"`
	All         []int `json:"all"`
}

type ndQuot struct {
	Name        int    `json:"name"`
	LevelParams []int  `json:"levelParams"`
	Type        int    `json:"type"`
	Kind        string `json:"kind"`
}

type ndInductiveVal struct {
	Name        int   `json:"name"`
	LevelParams []int `json:"levelParams"`
	Type        int   `json:"type"`
	NumParams   int   `json:"numParams"`
	NumIndices  int   `json:"numIndices"`
	All         []int `json:"all"`
	Ctors       []int `json:"ctors"`
	NumNested   int   `json:"numNested"`
	IsRec       bool  `json:"isRec"`
	IsUnsafe    bool  `json:"isUnsafe"`
	IsReflexive bool  `json:"isReflexive"`
}

type ndConstructorVal struct {
	Name        int   `json:"name"`
	LevelParams []int `json:"levelParams"`
	Type        int   `json:"type"`
	Induct      int   `json:"induct"`
	Cidx        int   `json:"cidx"`
	NumParams   int   `json:"numParams"`
	NumFields   int   `json:"numFields"`
	IsUnsafe    bool  `json:"isUnsafe"`
}

type ndRecursorRule struct {
	Ctor    int `json:"ctor"`
	NFields int `json:"nfields"`
	RHS     int `json:"rhs"`
}

type ndRecursorVal struct {
	Name        int              `json:"name"`
	LevelParams []int            `json:"levelParams"`
	Type        int              `json:"type"`
	All         []int            `json:"all"`
	NumParams   int              `json:"numParams"`
	NumIndices  int              `json:"numIndices"`
	NumMotives  int              `json:"numMotives"`
	NumMinors   int              `json:"numMinors"`
	Rules       []ndRecursorRule `json:"rules"`
	K           bool             `json:"k"`
	IsUnsafe    bool             `json:"isUnsafe"`
}

type ndInductive struct {
	Types []ndInductiveVal   `json:"types"`
	Ctors []ndConstructorVal `json:"ctors"`
	Recs  []ndRecursorVal    `json:"recs"`
}

type ndLine struct {
	Meta json.RawMessage `json:"meta,omitempty"`

	// Name
	In  *int       `json:"in,omitempty"`
	Str *ndNameStr `json:"str,omitempty"`
	Num *ndNameNum `json:"num,omitempty"`

	// Level
	Il    *int  `json:"il,omitempty"`
	Succ  *int  `json:"succ,omitempty"`
	Max   []int `json:"max,omitempty"`
	IMax  []int `json:"imax,omitempty"`
	Param *int  `json:"param,omitempty"`

	// Expr
	Ie      *int          `json:"ie,omitempty"`
	BVar    *int          `json:"bvar,omitempty"`
	Sort    *int          `json:"sort,omitempty"`
	Const   *ndExprConst  `json:"const,omitempty"`
	App     *ndExprApp    `json:"app,omitempty"`
	Lam     *ndExprBinder `json:"lam,omitempty"`
	ForallE *ndExprBinder `json:"forallE,omitempty"`
	LetE    *ndExprLet    `json:"letE,omitempty"`
	Proj    *ndExprProj   `json:"proj,omitempty"`
	NatVal  *string       `json:"natVal,omitempty"`
	StrVal  *string       `json:"strVal,omitempty"`
	MData   *ndExprMData  `json:"mdata,omitempty"`

	// Declarations
	Axiom     *ndAxiom     `json:"axiom,omitempty"`
	Def       *ndDef       `json:"def,omitempty"`
	Opaque    *ndOpaque    `json:"opaque,omitempty"`
	Thm       *ndThm       `json:"thm,omitempty"`
	Quot      *ndQuot      `json:"quot,omitempty"`
	Inductive *ndInductive `json:"inductive,omitempty"`
}

func readNDJSONLine(r *bufio.Reader) ([]byte, error) {
	line, err := r.ReadBytes('\n')
	if err != nil && err != io.EOF {
		return nil, err
	}
	line = bytes.TrimSpace(line)
	if len(line) == 0 && err == io.EOF {
		return nil, io.EOF
	}
	return line, nil
}

func resolveFullName(id int, names []nameNode, cache map[int]string) string {
	if id <= 0 || id >= len(names) {
		return ""
	}
	if s, ok := cache[id]; ok {
		return s
	}
	n := names[id]
	var leaf string
	if n.isNum {
		leaf = strconv.FormatInt(n.numVal, 10)
	} else {
		leaf = n.strVal
	}
	var full string
	if n.parent == 0 {
		full = leaf
	} else {
		pre := resolveFullName(n.parent, names, cache)
		if pre == "" {
			full = leaf
		} else {
			full = pre + "." + leaf
		}
	}
	cache[id] = full
	return full
}

func ensureSliceLen[T any](s []T, idx int) []T {
	if idx < len(s) {
		return s
	}
	if idx < cap(s) {
		return s[:idx+1]
	}
	newCap := cap(s) * 2
	if newCap <= idx {
		newCap = idx + 1
	}
	grown := make([]T, idx+1, newCap)
	copy(grown, s)
	return grown
}

// SliceNDJSONExport executes dependency-cone slicing of a lean4export v3.1.0
// NDJSON file for opts.Targets, emitting a self-contained, topologically ordered,
// densely re-indexed NDJSON file obeying PG2-3. Automatically dispatches to the
// bounded-RAM 3-pass reverse-scan rank1 streaming engine when opts.Streaming is
// set or when opts.InputPath is a seekable regular file >= 16 MiB.
func SliceNDJSONExport(opts NDJSONSliceOptions) NDJSONSliceReport {
	if opts.Streaming {
		return SliceNDJSONExportStreaming(opts)
	}
	if !opts.ForceInMemory && strings.TrimSpace(opts.InputPath) != "" {
		if st, err := os.Stat(opts.InputPath); err == nil && st.Mode().IsRegular() && st.Size() >= StreamAutoThresholdBytes {
			return SliceNDJSONExportStreaming(opts)
		}
	}
	targets := append([]string(nil), opts.Targets...)
	if strings.TrimSpace(opts.ComparatorPath) != "" {
		compTargets, cErr := loadComparatorTargets(opts.ComparatorPath)
		if cErr != nil {
			return NDJSONSliceReport{
				OK:                false,
				Verdict:           "FAIL",
				Version:           Version,
				MaxExprBudget:     opts.MaxExprBudget,
				WithinArenaBudget: true,
				TargetsRequested:  DedupStrings(targets),
				TargetsResolved:   []string{},
				Violations:        []string{fmt.Sprintf("load comparator targets %s: %v", opts.ComparatorPath, cErr)},
			}
		}
		targets = append(targets, compTargets...)
	}
	rep := NDJSONSliceReport{
		OK:                false,
		Verdict:           "FAIL",
		Version:           Version,
		MaxExprBudget:     opts.MaxExprBudget,
		WithinArenaBudget: true,
		TargetsRequested:  DedupStrings(targets),
		TargetsResolved:   []string{},
		Violations:        []string{},
	}
	if strings.TrimSpace(opts.InputPath) == "" || strings.TrimSpace(opts.OutputPath) == "" {
		rep.Violations = append(rep.Violations, "slice-export requires both InputPath and OutputPath")
		return rep
	}
	if len(rep.TargetsRequested) == 0 {
		rep.Violations = append(rep.Violations, "slice-export requires at least one target declaration name")
		return rep
	}

	st, err := os.Stat(opts.InputPath)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("stat input export: %v", err))
		return rep
	}
	rep.InputBytes = st.Size()

	// ---------------- Pass 1: Streaming structural index ----------------
	inFile, err := os.Open(opts.InputPath)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("open input export: %v", err))
		return rep
	}
	reader := bufio.NewReaderSize(inFile, 1024*1024)

	names := make([]nameNode, 1, 1024)  // index 0 = Name.anonymous
	levels := make([]levelNode, 1, 256) // index 0 = Level.zero
	exprs := make([]exprNode, 0, 2048)
	var decls []declMeta
	declByName := make(map[int]int, 1024)
	var quotDeclIdxs []int
	maxInID, maxIlID, maxIeID := 0, 0, -1
	minIeID := -1
	lineNum := 0

	for {
		raw, rErr := readNDJSONLine(reader)
		if rErr == io.EOF && len(raw) == 0 {
			break
		}
		if rErr != nil && rErr != io.EOF {
			_ = inFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("read line %d: %v", lineNum+1, rErr))
			return rep
		}
		curLine := lineNum
		lineNum++
		if len(raw) == 0 {
			if rErr == io.EOF {
				break
			}
			continue
		}

		var rec ndLine
		if uErr := json.Unmarshal(raw, &rec); uErr != nil {
			_ = inFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("parse NDJSON line %d: %v", curLine+1, uErr))
			return rep
		}

		switch {
		case len(rec.Meta) > 0:
			// header metadata; always emitted on pass 2

		case rec.In != nil:
			id := *rec.In
			if id > maxInID {
				maxInID = id
			}
			names = ensureSliceLen(names, id)
			if rec.Str != nil {
				names[id] = nameNode{parent: rec.Str.Pre, strVal: rec.Str.Str}
			} else if rec.Num != nil {
				names[id] = nameNode{parent: rec.Num.Pre, isNum: true, numVal: rec.Num.I}
			}
			rep.TotalNames++

		case rec.Il != nil:
			id := *rec.Il
			if id > maxIlID {
				maxIlID = id
			}
			levels = ensureSliceLen(levels, id)
			switch {
			case rec.Succ != nil:
				levels[id] = levelNode{kind: 1, a: *rec.Succ}
			case len(rec.Max) == 2:
				levels[id] = levelNode{kind: 2, a: rec.Max[0], b: rec.Max[1]}
			case len(rec.IMax) == 2:
				levels[id] = levelNode{kind: 3, a: rec.IMax[0], b: rec.IMax[1]}
			case rec.Param != nil:
				levels[id] = levelNode{kind: 4, a: *rec.Param}
			}
			rep.TotalLevels++

		case rec.Ie != nil:
			id := *rec.Ie
			if id > maxIeID {
				maxIeID = id
			}
			if minIeID == -1 || id < minIeID {
				minIeID = id
			}
			exprs = ensureSliceLen(exprs, id)
			switch {
			case rec.BVar != nil:
				exprs[id] = exprNode{kind: 1}
			case rec.Sort != nil:
				exprs[id] = exprNode{kind: 2, levelRef: *rec.Sort}
			case rec.Const != nil:
				usCopy := append([]int(nil), rec.Const.Us...)
				exprs[id] = exprNode{kind: 3, nameRef: rec.Const.Name, us: usCopy, triggersD: true}
			case rec.App != nil:
				exprs[id] = exprNode{kind: 4, exprRefs: []int{rec.App.Fn, rec.App.Arg}}
			case rec.Lam != nil:
				exprs[id] = exprNode{kind: 5, nameRef: rec.Lam.Name, exprRefs: []int{rec.Lam.Type, rec.Lam.Body}}
			case rec.ForallE != nil:
				exprs[id] = exprNode{kind: 6, nameRef: rec.ForallE.Name, exprRefs: []int{rec.ForallE.Type, rec.ForallE.Body}}
			case rec.LetE != nil:
				exprs[id] = exprNode{kind: 7, nameRef: rec.LetE.Name, exprRefs: []int{rec.LetE.Type, rec.LetE.Value, rec.LetE.Body}}
			case rec.Proj != nil:
				exprs[id] = exprNode{kind: 8, nameRef: rec.Proj.TypeName, exprRefs: []int{rec.Proj.Struct}, triggersD: true}
			case rec.NatVal != nil:
				exprs[id] = exprNode{kind: 9}
			case rec.StrVal != nil:
				exprs[id] = exprNode{kind: 10}
			case rec.MData != nil:
				exprs[id] = exprNode{kind: 11, exprRefs: []int{rec.MData.Expr}}
			}
			rep.TotalExprs++

		case rec.Axiom != nil:
			d := declMeta{
				lineIdx:  curLine,
				kind:     "axiom",
				names:    []int{rec.Axiom.Name},
				nameRefs: append([]int{rec.Axiom.Name}, rec.Axiom.LevelParams...),
				exprRefs: []int{rec.Axiom.Type},
			}
			idx := len(decls)
			decls = append(decls, d)
			declByName[rec.Axiom.Name] = idx

		case rec.Def != nil:
			nrefs := append([]int{rec.Def.Name}, rec.Def.LevelParams...)
			nrefs = append(nrefs, rec.Def.All...)
			d := declMeta{
				lineIdx:   curLine,
				kind:      "def",
				names:     []int{rec.Def.Name},
				nameRefs:  nrefs,
				exprRefs:  []int{rec.Def.Type, rec.Def.Value},
				constDeps: append([]int(nil), rec.Def.All...),
			}
			idx := len(decls)
			decls = append(decls, d)
			declByName[rec.Def.Name] = idx

		case rec.Opaque != nil:
			nrefs := append([]int{rec.Opaque.Name}, rec.Opaque.LevelParams...)
			nrefs = append(nrefs, rec.Opaque.All...)
			d := declMeta{
				lineIdx:   curLine,
				kind:      "opaque",
				names:     []int{rec.Opaque.Name},
				nameRefs:  nrefs,
				exprRefs:  []int{rec.Opaque.Type, rec.Opaque.Value},
				constDeps: append([]int(nil), rec.Opaque.All...),
			}
			idx := len(decls)
			decls = append(decls, d)
			declByName[rec.Opaque.Name] = idx

		case rec.Thm != nil:
			nrefs := append([]int{rec.Thm.Name}, rec.Thm.LevelParams...)
			nrefs = append(nrefs, rec.Thm.All...)
			d := declMeta{
				lineIdx:   curLine,
				kind:      "thm",
				names:     []int{rec.Thm.Name},
				nameRefs:  nrefs,
				exprRefs:  []int{rec.Thm.Type, rec.Thm.Value},
				constDeps: append([]int(nil), rec.Thm.All...),
			}
			idx := len(decls)
			decls = append(decls, d)
			declByName[rec.Thm.Name] = idx

		case rec.Quot != nil:
			d := declMeta{
				lineIdx:  curLine,
				kind:     "quot",
				names:    []int{rec.Quot.Name},
				nameRefs: append([]int{rec.Quot.Name}, rec.Quot.LevelParams...),
				exprRefs: []int{rec.Quot.Type},
			}
			idx := len(decls)
			decls = append(decls, d)
			declByName[rec.Quot.Name] = idx
			quotDeclIdxs = append(quotDeclIdxs, idx)

		case rec.Inductive != nil:
			d := declMeta{
				lineIdx: curLine,
				kind:    "inductive",
			}
			for _, iv := range rec.Inductive.Types {
				d.names = append(d.names, iv.Name)
				d.nameRefs = append(d.nameRefs, iv.Name)
				d.nameRefs = append(d.nameRefs, iv.LevelParams...)
				d.nameRefs = append(d.nameRefs, iv.All...)
				d.nameRefs = append(d.nameRefs, iv.Ctors...)
				d.exprRefs = append(d.exprRefs, iv.Type)
				d.constDeps = append(d.constDeps, iv.All...)
			}
			for _, cv := range rec.Inductive.Ctors {
				d.names = append(d.names, cv.Name)
				d.nameRefs = append(d.nameRefs, cv.Name, cv.Induct)
				d.nameRefs = append(d.nameRefs, cv.LevelParams...)
				d.exprRefs = append(d.exprRefs, cv.Type)
				d.constDeps = append(d.constDeps, cv.Induct)
			}
			for _, rv := range rec.Inductive.Recs {
				d.names = append(d.names, rv.Name)
				d.nameRefs = append(d.nameRefs, rv.Name)
				d.nameRefs = append(d.nameRefs, rv.LevelParams...)
				d.nameRefs = append(d.nameRefs, rv.All...)
				d.exprRefs = append(d.exprRefs, rv.Type)
				d.constDeps = append(d.constDeps, rv.All...)
				for _, rl := range rv.Rules {
					d.nameRefs = append(d.nameRefs, rl.Ctor)
					d.exprRefs = append(d.exprRefs, rl.RHS)
					d.constDeps = append(d.constDeps, rl.Ctor)
				}
			}
			idx := len(decls)
			decls = append(decls, d)
			for _, nm := range d.names {
				declByName[nm] = idx
			}
		}

		if rErr == io.EOF {
			break
		}
	}
	_ = inFile.Close()
	rep.InputLines = lineNum
	rep.TotalDecls = len(decls)

	// Map string declaration names -> declaration index
	nameCache := make(map[int]string, len(names))
	strToDeclIdx := make(map[string]int, len(declByName))
	natDeclIdx := -1
	strDeclIdx := -1
	for nmID, dIdx := range declByName {
		full := resolveFullName(nmID, names, nameCache)
		if full != "" {
			strToDeclIdx[full] = dIdx
			if full == "Nat" {
				natDeclIdx = dIdx
			} else if full == "String" {
				strDeclIdx = dIdx
			}
		}
	}

	// ---------------- Reverse-topological worklist closure ----------------
	keepName := newBitset(maxInID)
	keepLevel := newBitset(maxIlID)
	keepExpr := newBitset(max(0, maxIeID))
	keepDecl := newBitset(len(decls))

	var declQ []int
	var exprQ []int
	var levelQ []int
	var nameQ []int

	enqueueName := func(id int) {
		if id > 0 && id <= maxInID && keepName.set(id) {
			nameQ = append(nameQ, id)
		}
	}
	enqueueLevel := func(id int) {
		if id > 0 && id <= maxIlID && keepLevel.set(id) {
			levelQ = append(levelQ, id)
		}
	}
	enqueueExpr := func(id int) {
		if id >= 0 && id <= maxIeID && keepExpr.set(id) {
			exprQ = append(exprQ, id)
		}
	}
	enqueueDecl := func(dIdx int) {
		if dIdx >= 0 && dIdx < len(decls) && keepDecl.set(dIdx) {
			declQ = append(declQ, dIdx)
		}
	}

	for _, t := range rep.TargetsRequested {
		if dIdx, ok := strToDeclIdx[t]; ok {
			rep.TargetsResolved = append(rep.TargetsResolved, t)
			enqueueDecl(dIdx)
		} else {
			rep.TargetsMissing = append(rep.TargetsMissing, t)
		}
	}
	if len(rep.TargetsMissing) > 0 {
		rep.Violations = append(rep.Violations, fmt.Sprintf("missing target declarations in export: %s", strings.Join(rep.TargetsMissing, ", ")))
		return rep
	}

	for len(declQ) > 0 || len(exprQ) > 0 || len(levelQ) > 0 || len(nameQ) > 0 {
		for len(declQ) > 0 {
			dIdx := declQ[len(declQ)-1]
			declQ = declQ[:len(declQ)-1]
			d := decls[dIdx]
			if d.kind == "quot" {
				for _, qi := range quotDeclIdxs {
					enqueueDecl(qi)
				}
			}
			for _, nid := range d.nameRefs {
				enqueueName(nid)
			}
			for _, eid := range d.exprRefs {
				enqueueExpr(eid)
			}
			for _, depNm := range d.constDeps {
				if depIdx, ok := declByName[depNm]; ok {
					enqueueDecl(depIdx)
				}
			}
		}
		for len(exprQ) > 0 {
			eid := exprQ[len(exprQ)-1]
			exprQ = exprQ[:len(exprQ)-1]
			if eid < 0 || eid >= len(exprs) {
				continue
			}
			e := exprs[eid]
			if e.nameRef > 0 {
				enqueueName(e.nameRef)
			}
			if e.triggersD {
				if depIdx, ok := declByName[e.nameRef]; ok {
					enqueueDecl(depIdx)
				}
			}
			if e.levelRef > 0 {
				enqueueLevel(e.levelRef)
			}
			for _, u := range e.us {
				enqueueLevel(u)
			}
			for _, ce := range e.exprRefs {
				enqueueExpr(ce)
			}
			if e.kind == 9 && natDeclIdx >= 0 {
				enqueueDecl(natDeclIdx)
			}
			if e.kind == 10 && strDeclIdx >= 0 {
				enqueueDecl(strDeclIdx)
			}
		}
		for len(levelQ) > 0 {
			lid := levelQ[len(levelQ)-1]
			levelQ = levelQ[:len(levelQ)-1]
			if lid <= 0 || lid >= len(levels) {
				continue
			}
			lv := levels[lid]
			switch lv.kind {
			case 1:
				enqueueLevel(lv.a)
			case 2, 3:
				enqueueLevel(lv.a)
				enqueueLevel(lv.b)
			case 4:
				enqueueName(lv.a)
			}
		}
		for len(nameQ) > 0 {
			nid := nameQ[len(nameQ)-1]
			nameQ = nameQ[:len(nameQ)-1]
			if nid <= 0 || nid >= len(names) {
				continue
			}
			if names[nid].parent > 0 {
				enqueueName(names[nid].parent)
			}
		}
	}

	// Build monotone dense re-index tables (PG2-3: strictly order-preserving bijection).
	inMap := make([]int, maxInID+1)
	nextIn := 1
	for id := 1; id <= maxInID; id++ {
		if keepName.has(id) {
			inMap[id] = nextIn
			nextIn++
		}
	}
	rep.SlicedNames = nextIn - 1

	ilMap := make([]int, maxIlID+1)
	nextIl := 1
	for id := 1; id <= maxIlID; id++ {
		if keepLevel.has(id) {
			ilMap[id] = nextIl
			nextIl++
		}
	}
	rep.SlicedLevels = nextIl - 1

	ieBase := 0
	if minIeID > 0 {
		ieBase = minIeID
	}
	ieMap := make([]int, max(0, maxIeID+1))
	nextIe := ieBase
	for id := 0; id <= maxIeID; id++ {
		if keepExpr.has(id) {
			ieMap[id] = nextIe
			nextIe++
		}
	}
	rep.SlicedExprs = nextIe - ieBase

	if opts.MaxExprBudget > 0 && rep.SlicedExprs > opts.MaxExprBudget {
		rep.WithinArenaBudget = false
		rep.Violations = append(rep.Violations, fmt.Sprintf("EXCEEDS_CON_RON_ARENA_BUDGET: sliced_exprs=%d > max_expr_budget=%d", rep.SlicedExprs, opts.MaxExprBudget))
		return rep
	}

	// Mark kept declaration lines for O(1) pass-2 emission.
	keepDeclLine := make(map[int]struct{}, len(decls))
	for i, d := range decls {
		if keepDecl.has(i) {
			keepDeclLine[d.lineIdx] = struct{}{}
			rep.SlicedDecls++
		}
	}

	mapIn := func(id int) int {
		if id <= 0 {
			return 0
		}
		return inMap[id]
	}
	mapIl := func(id int) int {
		if id <= 0 {
			return 0
		}
		return ilMap[id]
	}
	mapIe := func(id int) int {
		return ieMap[id]
	}
	mapInSlice := func(xs []int) []int {
		if xs == nil {
			return []int{}
		}
		out := make([]int, len(xs))
		for i, v := range xs {
			out[i] = mapIn(v)
		}
		return out
	}
	mapIlSlice := func(xs []int) []int {
		if xs == nil {
			return []int{}
		}
		out := make([]int, len(xs))
		for i, v := range xs {
			out[i] = mapIl(v)
		}
		return out
	}

	// ---------------- Pass 2: Streaming re-indexed emission ----------------
	if dir := filepath.Dir(opts.OutputPath); dir != "" && dir != "." {
		if mkErr := os.MkdirAll(dir, 0o755); mkErr != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("create output dir: %v", mkErr))
			return rep
		}
	}
	inFile2, err := os.Open(opts.InputPath)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("re-open input export: %v", err))
		return rep
	}
	defer inFile2.Close()

	outFile, err := os.Create(opts.OutputPath)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("create output export: %v", err))
		return rep
	}
	hasher := sha256.New()
	bw := bufio.NewWriterSize(io.MultiWriter(outFile, hasher), 1024*1024)
	reader2 := bufio.NewReaderSize(inFile2, 1024*1024)

	writeRec := func(v any) error {
		b, mErr := json.Marshal(v)
		if mErr != nil {
			return mErr
		}
		if _, wErr := bw.Write(b); wErr != nil {
			return wErr
		}
		if err := bw.WriteByte('\n'); err != nil {
			return err
		}
		rep.OutputBytes += int64(len(b) + 1)
		rep.OutputLines++
		return nil
	}

	lineNum = 0
	for {
		raw, rErr := readNDJSONLine(reader2)
		if rErr == io.EOF && len(raw) == 0 {
			break
		}
		if rErr != nil && rErr != io.EOF {
			_ = outFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-2 read line %d: %v", lineNum+1, rErr))
			return rep
		}
		curLine := lineNum
		lineNum++
		if len(raw) == 0 {
			if rErr == io.EOF {
				break
			}
			continue
		}

		var rec ndLine
		if uErr := json.Unmarshal(raw, &rec); uErr != nil {
			_ = outFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-2 parse line %d: %v", curLine+1, uErr))
			return rep
		}

		var wErr error
		switch {
		case len(rec.Meta) > 0:
			if _, wErr = bw.Write(raw); wErr == nil {
				wErr = bw.WriteByte('\n')
				rep.OutputBytes += int64(len(raw) + 1)
				rep.OutputLines++
			}

		case rec.In != nil:
			if keepName.has(*rec.In) {
				newID := mapIn(*rec.In)
				if rec.Str != nil {
					wErr = writeRec(struct {
						Str ndNameStr `json:"str"`
						In  int       `json:"in"`
					}{
						Str: ndNameStr{Pre: mapIn(rec.Str.Pre), Str: rec.Str.Str},
						In:  newID,
					})
				} else if rec.Num != nil {
					wErr = writeRec(struct {
						Num ndNameNum `json:"num"`
						In  int       `json:"in"`
					}{
						Num: ndNameNum{Pre: mapIn(rec.Num.Pre), I: rec.Num.I},
						In:  newID,
					})
				}
			}

		case rec.Il != nil:
			if keepLevel.has(*rec.Il) {
				newID := mapIl(*rec.Il)
				switch {
				case rec.Succ != nil:
					wErr = writeRec(struct {
						Succ int `json:"succ"`
						Il   int `json:"il"`
					}{Succ: mapIl(*rec.Succ), Il: newID})
				case len(rec.Max) == 2:
					wErr = writeRec(struct {
						Max [2]int `json:"max"`
						Il  int    `json:"il"`
					}{Max: [2]int{mapIl(rec.Max[0]), mapIl(rec.Max[1])}, Il: newID})
				case len(rec.IMax) == 2:
					wErr = writeRec(struct {
						IMax [2]int `json:"imax"`
						Il   int    `json:"il"`
					}{IMax: [2]int{mapIl(rec.IMax[0]), mapIl(rec.IMax[1])}, Il: newID})
				case rec.Param != nil:
					wErr = writeRec(struct {
						Param int `json:"param"`
						Il    int `json:"il"`
					}{Param: mapIn(*rec.Param), Il: newID})
				}
			}

		case rec.Ie != nil:
			if keepExpr.has(*rec.Ie) {
				newID := mapIe(*rec.Ie)
				switch {
				case rec.BVar != nil:
					wErr = writeRec(struct {
						BVar int `json:"bvar"`
						Ie   int `json:"ie"`
					}{BVar: *rec.BVar, Ie: newID})
				case rec.Sort != nil:
					wErr = writeRec(struct {
						Sort int `json:"sort"`
						Ie   int `json:"ie"`
					}{Sort: mapIl(*rec.Sort), Ie: newID})
				case rec.Const != nil:
					wErr = writeRec(struct {
						Const ndExprConst `json:"const"`
						Ie    int         `json:"ie"`
					}{Const: ndExprConst{Name: mapIn(rec.Const.Name), Us: mapIlSlice(rec.Const.Us)}, Ie: newID})
				case rec.App != nil:
					wErr = writeRec(struct {
						App ndExprApp `json:"app"`
						Ie  int       `json:"ie"`
					}{App: ndExprApp{Fn: mapIe(rec.App.Fn), Arg: mapIe(rec.App.Arg)}, Ie: newID})
				case rec.Lam != nil:
					wErr = writeRec(struct {
						Lam ndExprBinder `json:"lam"`
						Ie  int          `json:"ie"`
					}{Lam: ndExprBinder{
						Name:       mapIn(rec.Lam.Name),
						Type:       mapIe(rec.Lam.Type),
						Body:       mapIe(rec.Lam.Body),
						BinderInfo: rec.Lam.BinderInfo,
					}, Ie: newID})
				case rec.ForallE != nil:
					wErr = writeRec(struct {
						ForallE ndExprBinder `json:"forallE"`
						Ie      int          `json:"ie"`
					}{ForallE: ndExprBinder{
						Name:       mapIn(rec.ForallE.Name),
						Type:       mapIe(rec.ForallE.Type),
						Body:       mapIe(rec.ForallE.Body),
						BinderInfo: rec.ForallE.BinderInfo,
					}, Ie: newID})
				case rec.LetE != nil:
					wErr = writeRec(struct {
						LetE ndExprLet `json:"letE"`
						Ie   int       `json:"ie"`
					}{LetE: ndExprLet{
						Name:   mapIn(rec.LetE.Name),
						Type:   mapIe(rec.LetE.Type),
						Value:  mapIe(rec.LetE.Value),
						Body:   mapIe(rec.LetE.Body),
						Nondep: rec.LetE.Nondep,
					}, Ie: newID})
				case rec.Proj != nil:
					wErr = writeRec(struct {
						Proj ndExprProj `json:"proj"`
						Ie   int        `json:"ie"`
					}{Proj: ndExprProj{
						TypeName: mapIn(rec.Proj.TypeName),
						Idx:      rec.Proj.Idx,
						Struct:   mapIe(rec.Proj.Struct),
					}, Ie: newID})
				case rec.NatVal != nil:
					wErr = writeRec(struct {
						NatVal string `json:"natVal"`
						Ie     int    `json:"ie"`
					}{NatVal: *rec.NatVal, Ie: newID})
				case rec.StrVal != nil:
					wErr = writeRec(struct {
						StrVal string `json:"strVal"`
						Ie     int    `json:"ie"`
					}{StrVal: *rec.StrVal, Ie: newID})
				case rec.MData != nil:
					wErr = writeRec(struct {
						MData ndExprMData `json:"mdata"`
						Ie    int         `json:"ie"`
					}{MData: ndExprMData{Expr: mapIe(rec.MData.Expr), Data: rec.MData.Data}, Ie: newID})
				}
			}

		default:
			if _, ok := keepDeclLine[curLine]; ok {
				switch {
				case rec.Axiom != nil:
					ax := *rec.Axiom
					ax.Name = mapIn(ax.Name)
					ax.LevelParams = mapInSlice(ax.LevelParams)
					ax.Type = mapIe(ax.Type)
					wErr = writeRec(struct {
						Axiom ndAxiom `json:"axiom"`
					}{Axiom: ax})
				case rec.Def != nil:
					df := *rec.Def
					df.Name = mapIn(df.Name)
					df.LevelParams = mapInSlice(df.LevelParams)
					df.Type = mapIe(df.Type)
					df.Value = mapIe(df.Value)
					df.All = mapInSlice(df.All)
					wErr = writeRec(struct {
						Def ndDef `json:"def"`
					}{Def: df})
				case rec.Opaque != nil:
					op := *rec.Opaque
					op.Name = mapIn(op.Name)
					op.LevelParams = mapInSlice(op.LevelParams)
					op.Type = mapIe(op.Type)
					op.Value = mapIe(op.Value)
					op.All = mapInSlice(op.All)
					wErr = writeRec(struct {
						Opaque ndOpaque `json:"opaque"`
					}{Opaque: op})
				case rec.Thm != nil:
					th := *rec.Thm
					th.Name = mapIn(th.Name)
					th.LevelParams = mapInSlice(th.LevelParams)
					th.Type = mapIe(th.Type)
					th.Value = mapIe(th.Value)
					th.All = mapInSlice(th.All)
					wErr = writeRec(struct {
						Thm ndThm `json:"thm"`
					}{Thm: th})
				case rec.Quot != nil:
					qt := *rec.Quot
					qt.Name = mapIn(qt.Name)
					qt.LevelParams = mapInSlice(qt.LevelParams)
					qt.Type = mapIe(qt.Type)
					wErr = writeRec(struct {
						Quot ndQuot `json:"quot"`
					}{Quot: qt})
				case rec.Inductive != nil:
					ind := ndInductive{
						Types: make([]ndInductiveVal, len(rec.Inductive.Types)),
						Ctors: make([]ndConstructorVal, len(rec.Inductive.Ctors)),
						Recs:  make([]ndRecursorVal, len(rec.Inductive.Recs)),
					}
					for i, iv := range rec.Inductive.Types {
						iv.Name = mapIn(iv.Name)
						iv.LevelParams = mapInSlice(iv.LevelParams)
						iv.Type = mapIe(iv.Type)
						iv.All = mapInSlice(iv.All)
						iv.Ctors = mapInSlice(iv.Ctors)
						ind.Types[i] = iv
					}
					for i, cv := range rec.Inductive.Ctors {
						cv.Name = mapIn(cv.Name)
						cv.LevelParams = mapInSlice(cv.LevelParams)
						cv.Type = mapIe(cv.Type)
						cv.Induct = mapIn(cv.Induct)
						ind.Ctors[i] = cv
					}
					for i, rv := range rec.Inductive.Recs {
						rv.Name = mapIn(rv.Name)
						rv.LevelParams = mapInSlice(rv.LevelParams)
						rv.Type = mapIe(rv.Type)
						rv.All = mapInSlice(rv.All)
						newRules := make([]ndRecursorRule, len(rv.Rules))
						for j, rl := range rv.Rules {
							rl.Ctor = mapIn(rl.Ctor)
							rl.RHS = mapIe(rl.RHS)
							newRules[j] = rl
						}
						rv.Rules = newRules
						ind.Recs[i] = rv
					}
					wErr = writeRec(struct {
						Inductive ndInductive `json:"inductive"`
					}{Inductive: ind})
				}
			}
		}

		if wErr != nil {
			_ = outFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-2 write line %d: %v", curLine+1, wErr))
			return rep
		}
		if rErr == io.EOF {
			break
		}
	}

	if fErr := bw.Flush(); fErr != nil {
		_ = outFile.Close()
		rep.Violations = append(rep.Violations, fmt.Sprintf("flush output export: %v", fErr))
		return rep
	}
	if cErr := outFile.Close(); cErr != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("close output export: %v", cErr))
		return rep
	}

	rep.OutputSHA256 = hex.EncodeToString(hasher.Sum(nil))
	rep.OK = true
	rep.Verdict = "PASS"
	return rep
}

func sha256File(path string) (int64, string, error) {
	f, err := os.Open(path)
	if err != nil {
		return 0, "", err
	}
	defer f.Close()
	h := sha256.New()
	n, err := io.Copy(h, f)
	if err != nil {
		return 0, "", err
	}
	return n, hex.EncodeToString(h.Sum(nil)), nil
}

// ReplayExport runs standalone external verification kernels (leanchecker-paranoid,
// nanoda_bin, con-leche, con-ron, plus --compare modes when ChallengeExportPath is
// set) over exported NDJSON files with 5-state KernelVerdict attribution and
// optional MIMALLOC_GENERIC_COLLECT tuning.
func ReplayExport(ctx context.Context, opts ReplayExportOptions) ReplayExportReport {
	start := time.Now()
	rep := ReplayExportReport{
		OK:              false,
		Verdict:         "FAIL",
		Version:         Version,
		MimallocCollect: opts.MimallocGenericCollect,
		Outcomes:        []KernelExecutionOutcome{},
		KernelsPassed:   []string{},
		Violations:      []string{},
	}

	if strings.TrimSpace(opts.SolutionExportPath) == "" {
		rep.Violations = append(rep.Violations, "replay-export requires --solution-export <file.ndjson>")
		return rep
	}
	absSol, err := filepath.Abs(opts.SolutionExportPath)
	if err != nil {
		absSol = opts.SolutionExportPath
	}
	solSize, solSHA, err := sha256File(absSol)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("read solution export: %v", err))
		return rep
	}
	rep.SolutionBytes = solSize
	rep.SolutionSHA256 = solSHA

	absChal := ""
	if strings.TrimSpace(opts.ChallengeExportPath) != "" {
		absChal, err = filepath.Abs(opts.ChallengeExportPath)
		if err != nil {
			absChal = opts.ChallengeExportPath
		}
		cSize, cSHA, cErr := sha256File(absChal)
		if cErr != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("read challenge export: %v", cErr))
			return rep
		}
		rep.ChallengeBytes = cSize
		rep.ChallengeSHA256 = cSHA
	}

	tmpDir, err := os.MkdirTemp("", "palomar_replay_*")
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("create temp dir: %v", err))
		return rep
	}
	defer os.RemoveAll(tmpDir)

	nanodaCfgPath := filepath.Join(tmpDir, "nanoda_config.json")
	cfgBytes, _ := json.Marshal(nanodaConfig{
		ExportFilePath:          absSol,
		UseStdin:                false,
		PermittedAxioms:         []string{"propext", "Classical.choice", "Quot.sound"},
		UnpermittedAxiomHardErr: true,
		NatExtension:            true,
		StringExtension:         true,
		PrintSuccessMessage:     true,
	})
	if wErr := os.WriteFile(nanodaCfgPath, cfgBytes, 0o600); wErr != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("write nanoda config: %v", wErr))
		return rep
	}

	tcBinDir := ""
	if prefix, pErr := ResolveLeanToolchainPrefix(""); pErr == nil {
		tcBinDir = filepath.Join(prefix, "bin")
	}

	type kSpec struct {
		name string
		tool string
		args []string
	}
	specs := []kSpec{
		{name: "leanchecker-paranoid", tool: "leanchecker-paranoid", args: []string{"--from-export", absSol}},
		{name: "nanoda_bin", tool: "nanoda_bin", args: []string{nanodaCfgPath}},
		{name: "con-leche", tool: "con-leche", args: []string{absSol}},
		{name: "con-ron", tool: "con-ron", args: []string{absSol}},
	}
	if absChal != "" {
		specs = append(specs,
			kSpec{name: "con-leche --compare", tool: "con-leche", args: []string{"--compare", absChal, absSol}},
			kSpec{name: "con-ron --compare", tool: "con-ron", args: []string{"--compare", absChal, absSol}},
		)
	}

	timeout := 120 * time.Second
	if opts.TimeoutSec > 0 {
		timeout = time.Duration(opts.TimeoutSec) * time.Second
	}
	extraEnv := MimallocEnv(opts.MimallocGenericCollect)

	type runRes struct {
		outcome KernelExecutionOutcome
		skip    string
		viol    string
	}
	results := make([]runRes, len(specs))
	var wg sync.WaitGroup
	for idx, sp := range specs {
		wg.Add(1)
		go func(i int, ks kSpec) {
			defer wg.Done()
			if opts.MaxExportBytes > 0 && solSize > opts.MaxExportBytes {
				results[i] = runRes{
					outcome: KernelExecutionOutcome{
						Kernel:      ks.name,
						Verdict:     KernelVerdictExportLimit,
						ExitCode:    0,
						ExportBytes: solSize,
						Detail:      fmt.Sprintf("solution_bytes=%d > max_export_bytes=%d", solSize, opts.MaxExportBytes),
					},
					viol: fmt.Sprintf("kernel %s NO_VERDICT_EXPORT_LIMIT: export exceeds %d bytes", ks.name, opts.MaxExportBytes),
				}
				return
			}
			exePath, ok := ResolveKernelBin(opts.KernelBinDir, tcBinDir, ks.tool)
			if !ok {
				if opts.AllowMissingExternalKernels {
					results[i] = runRes{skip: ks.name + ":missing_binary_allowed"}
					return
				}
				results[i] = runRes{
					outcome: KernelExecutionOutcome{
						Kernel:      ks.name,
						Verdict:     KernelVerdictReject,
						ExitCode:    -1,
						ExportBytes: solSize,
						Detail:      "missing kernel binary",
					},
					viol: fmt.Sprintf("kernel binary missing (%s)", ks.name),
				}
				return
			}
			outStr, errStr, runErr := runBoundedCmd(ctx, timeout, tmpDir, extraEnv, exePath, ks.args...)
			code := ExtractExitCode(runErr)
			verdict := ClassifyKernelExecution(code, runErr, errStr, solSize, opts.MaxExportBytes)
			detail := clipSnippet(errStr, 200)
			if detail == "" {
				detail = clipSnippet(outStr, 200)
			}
			res := runRes{
				outcome: KernelExecutionOutcome{
					Kernel:      ks.name,
					Verdict:     verdict,
					ExitCode:    code,
					ExportBytes: solSize,
					Detail:      detail,
				},
			}
			if verdict != KernelVerdictPass {
				res.viol = fmt.Sprintf("kernel %s %s (exit=%d): %s", ks.name, verdict, code, detail)
			}
			results[i] = res
		}(idx, sp)
	}
	wg.Wait()

	required := 0
	for _, r := range results {
		if r.skip != "" {
			rep.KernelsSkipped = append(rep.KernelsSkipped, r.skip)
			continue
		}
		required++
		rep.Outcomes = append(rep.Outcomes, r.outcome)
		if r.outcome.Verdict == KernelVerdictPass {
			rep.KernelsPassed = append(rep.KernelsPassed, r.outcome.Kernel)
		}
		if r.viol != "" {
			rep.Violations = append(rep.Violations, r.viol)
		}
	}
	slices.Sort(rep.KernelsPassed)
	slices.Sort(rep.KernelsSkipped)
	rep.Quorum = EvaluateQuorum(required, rep.Outcomes)

	if rep.Quorum.Sealed && len(rep.Violations) == 0 {
		rep.OK = true
		rep.Verdict = "PASS"
	} else if rep.Quorum.Rejected == 0 && (rep.Quorum.OOM > 0 || rep.Quorum.ExportLimit > 0 || rep.Quorum.Unsupported > 0) {
		rep.OK = false
		rep.Verdict = "NO_VERDICT"
	} else {
		rep.OK = false
		rep.Verdict = "FAIL"
	}

	if !opts.StripHostPaths {
		rep.DurationMs = time.Since(start).Milliseconds()
	} else {
		home := userHomeDir()
		for i := range rep.Violations {
			rep.Violations[i] = sanitizeTextHostPaths(rep.Violations[i], "", home)
		}
		for i := range rep.Outcomes {
			rep.Outcomes[i].Detail = sanitizeTextHostPaths(rep.Outcomes[i].Detail, "", home)
		}
	}
	return rep
}

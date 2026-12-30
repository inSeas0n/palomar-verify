package palomar

import (
	"bufio"
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"math/bits"
	"os"
	"path/filepath"
	"runtime"
	"strconv"
	"strings"
)

// StreamAutoThresholdBytes enables the bounded-RAM 3-pass reverse-scan rank1
// slicer automatically for seekable regular NDJSON files >= 16 MiB.
const StreamAutoThresholdBytes int64 = 16 * 1024 * 1024

const (
	streamReadChunkBytes = 4 * 1024 * 1024 // 4 MiB forward & reverse I/O blocks
	maxReverseSweeps     = 8               // guaranteed monotone fixpoint guard
)

// Rank1Index provides O(1) succinct popcount rank1 queries over a bitset using
// one uint32 cumulative prefix-sum word per 64 bits (O(N/16) bytes; zero []int remap arrays).
type Rank1Index struct {
	bs     *bitset
	prefix []uint32 // len = len(bs.words)+1; prefix[w] = sum_{k<w} popcount(words[k])
}

// BuildRank1Index precomputes cumulative 64-bit word popcounts over bs.
func BuildRank1Index(bs *bitset) *Rank1Index {
	n := len(bs.words)
	prefix := make([]uint32, n+1)
	var acc uint32
	for i := 0; i < n; i++ {
		prefix[i] = acc
		acc += uint32(bits.OnesCount64(bs.words[i]))
	}
	prefix[n] = acc
	return &Rank1Index{bs: bs, prefix: prefix}
}

// Rank1 returns the number of set bits strictly before id (in [0, id)).
// Monotone strictly increasing on set positions (PG2-3 / Lean rank1_strict_mono).
func (r *Rank1Index) Rank1(id int) int {
	if id <= 0 || r == nil || len(r.bs.words) == 0 {
		return 0
	}
	w := id >> 6
	if w >= len(r.bs.words) {
		return int(r.prefix[len(r.bs.words)])
	}
	mask := (uint64(1) << uint(id&63)) - 1
	return int(r.prefix[w]) + bits.OnesCount64(r.bs.words[w]&mask)
}

// Total returns the total number of set bits in the underlying bitset.
func (r *Rank1Index) Total() int {
	if r == nil || len(r.prefix) == 0 {
		return 0
	}
	return int(r.prefix[len(r.prefix)-1])
}

// Rank1OverBoolSlice builds a bitset from mask and returns Rank1(idx), exposed for
// differential verification against Pure-Init Lean 4 golden vectors across multi-word boundaries.
func Rank1OverBoolSlice(mask []bool, idx int) (rank int, total int) {
	bs := newBitset(max(0, len(mask)-1))
	for i, keep := range mask {
		if keep {
			bs.set(i)
		}
	}
	ri := BuildRank1Index(bs)
	return ri.Rank1(idx), ri.Total()
}

// nameArena stores Lean Name segments compactly during Pass 1 without Go string
// heap pointers (dropped immediately once target declaration IDs are resolved).
type nameArena struct {
	parent  []int32
	strOff  []uint32
	strLen  []uint32 // bit 31 marks numeric segment (stored in numVals)
	strBuf  []byte
	numVals map[int]int64
}

const nameNumFlag uint32 = 1 << 31

func newNameArena() *nameArena {
	return &nameArena{
		parent:  make([]int32, 1, 1024),
		strOff:  make([]uint32, 1, 1024),
		strLen:  make([]uint32, 1, 1024),
		strBuf:  make([]byte, 0, 16384),
		numVals: make(map[int]int64),
	}
}

func (a *nameArena) ensure(id int) {
	if id < len(a.parent) {
		return
	}
	need := id + 1
	if need <= cap(a.parent) {
		a.parent = a.parent[:need]
		a.strOff = a.strOff[:need]
		a.strLen = a.strLen[:need]
		return
	}
	newCap := cap(a.parent) * 2
	if newCap < need {
		newCap = need
	}
	gp := make([]int32, need, newCap)
	copy(gp, a.parent)
	a.parent = gp

	goff := make([]uint32, need, newCap)
	copy(goff, a.strOff)
	a.strOff = goff

	glen := make([]uint32, need, newCap)
	copy(glen, a.strLen)
	a.strLen = glen
}

func (a *nameArena) addStr(id, parent int, seg []byte) {
	a.ensure(id)
	a.parent[id] = int32(parent)
	a.strOff[id] = uint32(len(a.strBuf))
	a.strLen[id] = uint32(len(seg))
	a.strBuf = append(a.strBuf, seg...)
}

func (a *nameArena) addNum(id, parent int, val int64) {
	a.ensure(id)
	a.parent[id] = int32(parent)
	a.strLen[id] = nameNumFlag
	a.numVals[id] = val
}

// resolveInto writes the full dotted Lean declaration name for id into dst[:0]
// with zero heap allocations.
func (a *nameArena) resolveInto(id int, dst []byte) []byte {
	dst = dst[:0]
	if id <= 0 || id >= len(a.parent) {
		return dst
	}
	var stackBuf [64]int
	chain := stackBuf[:0]
	cur := id
	for cur > 0 && cur < len(a.parent) && len(chain) < 128 {
		chain = append(chain, cur)
		cur = int(a.parent[cur])
	}
	for i := len(chain) - 1; i >= 0; i-- {
		if len(dst) > 0 {
			dst = append(dst, '.')
		}
		cid := chain[i]
		ln := a.strLen[cid]
		if (ln & nameNumFlag) != 0 {
			dst = strconv.AppendInt(dst, a.numVals[cid], 10)
		} else {
			off := a.strOff[cid]
			dst = append(dst, a.strBuf[off:off+ln]...)
		}
	}
	return dst
}

// loadComparatorTargets extracts theorem_names / theorems from a comparator.json file.
func loadComparatorTargets(path string) ([]string, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	var doc map[string]any
	if err := json.Unmarshal(raw, &doc); err != nil {
		return nil, err
	}
	var out []string
	for _, key := range []string{"theorem_names", "theorems"} {
		if arr, ok := doc[key].([]any); ok {
			for _, item := range arr {
				if s, ok := item.(string); ok {
					if t := strings.TrimSpace(s); t != "" {
						out = append(out, t)
					}
				}
			}
		}
	}
	return DedupStrings(out), nil
}

// scanFileReverse reads f backward from EOF to BOF in chunkSize blocks via ReadAt,
// invoking visit(trimmedNonEmptyLine) for every complete line in exact reverse file order.
func scanFileReverse(f *os.File, fileSize int64, chunkSize int, visit func(line []byte) error) error {
	if fileSize <= 0 {
		return nil
	}
	if chunkSize <= 0 {
		chunkSize = streamReadChunkBytes
	}
	readBuf := make([]byte, chunkSize)
	workBuf := make([]byte, 0, chunkSize+4096)
	tail := make([]byte, 0, 4096)

	pos := fileSize
	for pos > 0 {
		start := pos - int64(chunkSize)
		if start < 0 {
			start = 0
		}
		n := int(pos - start)
		if _, err := f.ReadAt(readBuf[:n], start); err != nil && err != io.EOF {
			return err
		}

		// Assemble combined = readBuf[:n] + tail in reusable workBuf.
		workBuf = append(workBuf[:0], readBuf[:n]...)
		workBuf = append(workBuf, tail...)

		isBOF := start == 0
		end := len(workBuf)
		for {
			nl := bytes.LastIndexByte(workBuf[:end], '\n')
			if nl < 0 {
				if isBOF {
					line := bytes.TrimSpace(workBuf[:end])
					if len(line) > 0 {
						if err := visit(line); err != nil {
							return err
						}
					}
					tail = tail[:0]
				} else {
					tail = append(tail[:0], workBuf[:end]...)
				}
				break
			}
			line := bytes.TrimSpace(workBuf[nl+1 : end])
			if len(line) > 0 {
				if err := visit(line); err != nil {
					return err
				}
			}
			end = nl
		}
		pos = start
	}
	return nil
}

// SliceNDJSONExportStreaming executes the bounded-RAM 3-pass reverse-scan rank1
// dependency-cone slicer over a seekable lean4export v3.1.0 NDJSON file:
//   - Pass 1 (Forward): indexes ONLY `in` Name segments + decl name IDs + `quot` IDs (0 `ie` in RAM)
//   - Pass 2 (Reverse EOF -> BOF in 4 MiB chunks): compact []uint64 bitset closure with monotone fixpoint guard
//   - Pass 3 (Forward): O(1) succinct rank1 prefix-sum re-indexing + zero-alloc emission + SHA-256
//
// Produces bit-for-bit identical output and OutputSHA256 to the in-memory reference SliceNDJSONExport.
func SliceNDJSONExportStreaming(opts NDJSONSliceOptions) NDJSONSliceReport {
	targets := append([]string(nil), opts.Targets...)
	if strings.TrimSpace(opts.ComparatorPath) != "" {
		compTargets, cErr := loadComparatorTargets(opts.ComparatorPath)
		if cErr != nil {
			return NDJSONSliceReport{
				OK:                false,
				Verdict:           "FAIL",
				Version:           Version,
				StreamingMode:     true,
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
		StreamingMode:     true,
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

	inFile, err := os.Open(opts.InputPath)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("open input export: %v", err))
		return rep
	}
	defer inFile.Close()

	// ---------------- Pass 1: Forward Name & Declaration-Name Index (0 ie in RAM) ----------------
	reader1 := bufio.NewReaderSize(inFile, streamReadChunkBytes)
	arena := newNameArena()
	isDeclName := newBitset(1024)
	var quotNames []int

	maxInID, maxIlID, maxIeID := 0, 0, -1
	minIeID := -1
	lastInID, lastIlID, lastIeID := -1, -1, -1
	inMono, ilMono, ieMono := true, true, true
	lineNum := 0

	var fast ndFastRec
	for {
		raw, rErr := readNDJSONLine(reader1)
		if rErr == io.EOF && len(raw) == 0 {
			break
		}
		if rErr != nil && rErr != io.EOF {
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-1 read line %d: %v", lineNum+1, rErr))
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

		if sErr := scanNDJSONLine(raw, &fast, true); sErr != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("parse NDJSON line %d: %v", curLine+1, sErr))
			return rep
		}

		if fast.needsJSONFallback && fast.kind != ndKindMeta && !(fast.kind == ndKindIeMData && fast.id >= 0) {
			var rec ndLine
			if uErr := json.Unmarshal(raw, &rec); uErr != nil {
				rep.Violations = append(rep.Violations, fmt.Sprintf("parse NDJSON line %d: %v", curLine+1, uErr))
				return rep
			}
			switch {
			case len(rec.Meta) > 0:
			case rec.In != nil:
				id := *rec.In
				if id <= lastInID {
					inMono = false
				}
				lastInID = id
				if id > maxInID {
					maxInID = id
				}
				if rec.Str != nil {
					arena.addStr(id, rec.Str.Pre, []byte(rec.Str.Str))
				} else if rec.Num != nil {
					arena.addNum(id, rec.Num.Pre, rec.Num.I)
				}
				rep.TotalNames++
			case rec.Il != nil:
				id := *rec.Il
				if id <= lastIlID {
					ilMono = false
				}
				lastIlID = id
				if id > maxIlID {
					maxIlID = id
				}
				rep.TotalLevels++
			case rec.Ie != nil:
				id := *rec.Ie
				if id <= lastIeID {
					ieMono = false
				}
				lastIeID = id
				if id > maxIeID {
					maxIeID = id
				}
				if minIeID == -1 || id < minIeID {
					minIeID = id
				}
				rep.TotalExprs++
			case rec.Axiom != nil:
				isDeclName.set(rec.Axiom.Name)
				rep.TotalDecls++
			case rec.Def != nil:
				isDeclName.set(rec.Def.Name)
				rep.TotalDecls++
			case rec.Opaque != nil:
				isDeclName.set(rec.Opaque.Name)
				rep.TotalDecls++
			case rec.Thm != nil:
				isDeclName.set(rec.Thm.Name)
				rep.TotalDecls++
			case rec.Quot != nil:
				isDeclName.set(rec.Quot.Name)
				quotNames = append(quotNames, rec.Quot.Name)
				rep.TotalDecls++
			case rec.Inductive != nil:
				for _, iv := range rec.Inductive.Types {
					isDeclName.set(iv.Name)
				}
				for _, cv := range rec.Inductive.Ctors {
					isDeclName.set(cv.Name)
				}
				for _, rv := range rec.Inductive.Recs {
					isDeclName.set(rv.Name)
				}
				rep.TotalDecls++
			}
		} else {
			switch fast.kind {
			case ndKindMeta:
			case ndKindInStr:
				id := fast.id
				if id <= lastInID {
					inMono = false
				}
				lastInID = id
				if id > maxInID {
					maxInID = id
				}
				if !fast.strHasEscape {
					arena.addStr(id, fast.a, raw[fast.strStart:fast.strEnd])
				} else {
					s, dErr := decodeRawString(raw, &fast)
					if dErr != nil {
						rep.Violations = append(rep.Violations, fmt.Sprintf("decode string line %d: %v", curLine+1, dErr))
						return rep
					}
					arena.addStr(id, fast.a, []byte(s))
				}
				rep.TotalNames++
			case ndKindInNum:
				id := fast.id
				if id <= lastInID {
					inMono = false
				}
				lastInID = id
				if id > maxInID {
					maxInID = id
				}
				arena.addNum(id, fast.a, fast.i64)
				rep.TotalNames++
			case ndKindIlSucc, ndKindIlMax, ndKindIlIMax, ndKindIlParam:
				id := fast.id
				if id <= lastIlID {
					ilMono = false
				}
				lastIlID = id
				if id > maxIlID {
					maxIlID = id
				}
				rep.TotalLevels++
			case ndKindIeBVar, ndKindIeSort, ndKindIeConst, ndKindIeApp, ndKindIeLam, ndKindIeForallE, ndKindIeLetE, ndKindIeProj, ndKindIeNatVal, ndKindIeStrVal, ndKindIeMData:
				id := fast.id
				if id <= lastIeID {
					ieMono = false
				}
				lastIeID = id
				if id > maxIeID {
					maxIeID = id
				}
				if minIeID == -1 || id < minIeID {
					minIeID = id
				}
				rep.TotalExprs++
			case ndKindAxiom, ndKindDef, ndKindOpaque, ndKindThm:
				isDeclName.set(fast.a)
				rep.TotalDecls++
			case ndKindQuot:
				isDeclName.set(fast.a)
				quotNames = append(quotNames, fast.a)
				rep.TotalDecls++
			}
		}

		if rErr == io.EOF {
			break
		}
	}
	rep.InputLines = lineNum
	rep.PassesExecuted = 1

	// Resolve requested target names + Nat/String backing decl IDs, then drop nameArena.
	targetWant := make(map[string]int, len(rep.TargetsRequested))
	for _, t := range rep.TargetsRequested {
		targetWant[t] = -1
	}
	natDeclNameID := -1
	strDeclNameID := -1
	var nameScratch []byte
	for wIdx, w := range isDeclName.words {
		for w != 0 {
			tz := bits.TrailingZeros64(w)
			nmID := (wIdx << 6) + tz
			w &= w - 1
			if nmID <= 0 || nmID > maxInID {
				continue
			}
			full := arena.resolveInto(nmID, nameScratch)
			nameScratch = full
			if _, ok := targetWant[string(full)]; ok {
				targetWant[string(full)] = nmID
			}
			if len(full) == 3 && bytes.Equal(full, []byte("Nat")) {
				natDeclNameID = nmID
			} else if len(full) == 6 && bytes.Equal(full, []byte("String")) {
				strDeclNameID = nmID
			}
		}
	}
	// Release Pass-1 name storage immediately before allocating Pass-2 bitsets.
	arena = nil
	runtime.GC()

	targetIDs := make([]int, 0, len(rep.TargetsRequested))
	for _, t := range rep.TargetsRequested {
		if nmID := targetWant[t]; nmID > 0 {
			rep.TargetsResolved = append(rep.TargetsResolved, t)
			targetIDs = append(targetIDs, nmID)
		} else {
			rep.TargetsMissing = append(rep.TargetsMissing, t)
		}
	}
	if len(rep.TargetsMissing) > 0 {
		rep.Violations = append(rep.Violations, fmt.Sprintf("missing target declarations in export: %s", strings.Join(rep.TargetsMissing, ", ")))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}

	// ---------------- Pass 2: Reverse EOF -> BOF Bitset Closure with Fixpoint Guard ----------------
	keepIn := newBitset(maxInID)
	keepIl := newBitset(maxIlID)
	keepIe := newBitset(max(0, maxIeID))
	keepDeclName := newBitset(maxInID)
	declSeen := newBitset(maxInID)

	for _, tid := range targetIDs {
		keepDeclName.set(tid)
	}

	converged := false
	for sweep := 1; sweep <= maxReverseSweeps; sweep++ {
		clear(declSeen.words)
		minInSeen := math.MaxInt
		minIlSeen := math.MaxInt
		minIeSeen := math.MaxInt
		lateBackEdges := 0

		markIn := func(id int) {
			if id > 0 && id <= maxInID && keepIn.set(id) {
				if !inMono || id >= minInSeen {
					lateBackEdges++
				}
			}
		}
		markIl := func(id int) {
			if id > 0 && id <= maxIlID && keepIl.set(id) {
				if !ilMono || id >= minIlSeen {
					lateBackEdges++
				}
			}
		}
		markIe := func(id int) {
			if id >= 0 && id <= maxIeID && keepIe.set(id) {
				if !ieMono || id >= minIeSeen {
					lateBackEdges++
				}
			}
		}
		markDecl := func(nm int) {
			if nm > 0 && nm <= maxInID && isDeclName.has(nm) && keepDeclName.set(nm) {
				if declSeen.has(nm) {
					lateBackEdges++
				}
			}
		}

		visitErr := scanFileReverse(inFile, rep.InputBytes, streamReadChunkBytes, func(raw []byte) error {
			if sErr := scanNDJSONLine(raw, &fast, false); sErr != nil {
				return sErr
			}

			if fast.needsJSONFallback && fast.kind != ndKindMeta {
				if fast.kind == ndKindIeMData && fast.id >= 0 {
					id := fast.id
					if id >= 0 && id < minIeSeen {
						minIeSeen = id
					}
					if id >= 0 && keepIe.has(id) {
						var rec ndLine
						if uErr := json.Unmarshal(raw, &rec); uErr != nil {
							return uErr
						}
						if rec.MData != nil {
							markIe(rec.MData.Expr)
						}
					}
					return nil
				}
				var rec ndLine
				if uErr := json.Unmarshal(raw, &rec); uErr != nil {
					return uErr
				}
				switch {
				case rec.In != nil:
					id := *rec.In
					if id < minInSeen {
						minInSeen = id
					}
					if keepIn.has(id) {
						if rec.Str != nil {
							markIn(rec.Str.Pre)
						} else if rec.Num != nil {
							markIn(rec.Num.Pre)
						}
					}
				case rec.Il != nil:
					id := *rec.Il
					if id < minIlSeen {
						minIlSeen = id
					}
					if keepIl.has(id) {
						switch {
						case rec.Succ != nil:
							markIl(*rec.Succ)
						case len(rec.Max) == 2:
							markIl(rec.Max[0])
							markIl(rec.Max[1])
						case len(rec.IMax) == 2:
							markIl(rec.IMax[0])
							markIl(rec.IMax[1])
						case rec.Param != nil:
							markIn(*rec.Param)
						}
					}
				case rec.Ie != nil:
					id := *rec.Ie
					if id < minIeSeen {
						minIeSeen = id
					}
					if keepIe.has(id) {
						switch {
						case rec.Sort != nil:
							markIl(*rec.Sort)
						case rec.Const != nil:
							markIn(rec.Const.Name)
							markDecl(rec.Const.Name)
							for _, u := range rec.Const.Us {
								markIl(u)
							}
						case rec.App != nil:
							markIe(rec.App.Fn)
							markIe(rec.App.Arg)
						case rec.Lam != nil:
							markIn(rec.Lam.Name)
							markIe(rec.Lam.Type)
							markIe(rec.Lam.Body)
						case rec.ForallE != nil:
							markIn(rec.ForallE.Name)
							markIe(rec.ForallE.Type)
							markIe(rec.ForallE.Body)
						case rec.LetE != nil:
							markIn(rec.LetE.Name)
							markIe(rec.LetE.Type)
							markIe(rec.LetE.Value)
							markIe(rec.LetE.Body)
						case rec.Proj != nil:
							markIn(rec.Proj.TypeName)
							markDecl(rec.Proj.TypeName)
							markIe(rec.Proj.Struct)
						case rec.NatVal != nil:
							if natDeclNameID > 0 {
								markDecl(natDeclNameID)
							}
						case rec.StrVal != nil:
							if strDeclNameID > 0 {
								markDecl(strDeclNameID)
							}
						case rec.MData != nil:
							markIe(rec.MData.Expr)
						}
					}
				case rec.Inductive != nil:
					kept := false
					for _, iv := range rec.Inductive.Types {
						if keepDeclName.has(iv.Name) {
							kept = true
							break
						}
					}
					if !kept {
						for _, cv := range rec.Inductive.Ctors {
							if keepDeclName.has(cv.Name) {
								kept = true
								break
							}
						}
					}
					if !kept {
						for _, rv := range rec.Inductive.Recs {
							if keepDeclName.has(rv.Name) {
								kept = true
								break
							}
						}
					}
					if kept {
						// First mark all introduced names of this inductive block as kept so
						// intra-block constDeps do not trigger false lateBackEdges.
						for _, iv := range rec.Inductive.Types {
							keepDeclName.set(iv.Name)
						}
						for _, cv := range rec.Inductive.Ctors {
							keepDeclName.set(cv.Name)
						}
						for _, rv := range rec.Inductive.Recs {
							keepDeclName.set(rv.Name)
						}
						for _, iv := range rec.Inductive.Types {
							markIn(iv.Name)
							for _, lp := range iv.LevelParams {
								markIn(lp)
							}
							for _, a := range iv.All {
								markIn(a)
								markDecl(a)
							}
							for _, c := range iv.Ctors {
								markIn(c)
							}
							markIe(iv.Type)
						}
						for _, cv := range rec.Inductive.Ctors {
							markIn(cv.Name)
							markIn(cv.Induct)
							markDecl(cv.Induct)
							for _, lp := range cv.LevelParams {
								markIn(lp)
							}
							markIe(cv.Type)
						}
						for _, rv := range rec.Inductive.Recs {
							markIn(rv.Name)
							for _, lp := range rv.LevelParams {
								markIn(lp)
							}
							for _, a := range rv.All {
								markIn(a)
								markDecl(a)
							}
							markIe(rv.Type)
							for _, rl := range rv.Rules {
								markIn(rl.Ctor)
								markDecl(rl.Ctor)
								markIe(rl.RHS)
							}
						}
					}
					for _, iv := range rec.Inductive.Types {
						declSeen.set(iv.Name)
					}
					for _, cv := range rec.Inductive.Ctors {
						declSeen.set(cv.Name)
					}
					for _, rv := range rec.Inductive.Recs {
						declSeen.set(rv.Name)
					}
				}
				return nil
			}

			switch fast.kind {
			case ndKindMeta:
				// always kept

			case ndKindInStr, ndKindInNum:
				id := fast.id
				if id < minInSeen {
					minInSeen = id
				}
				if keepIn.has(id) {
					markIn(fast.a)
				}

			case ndKindIlSucc:
				id := fast.id
				if id < minIlSeen {
					minIlSeen = id
				}
				if keepIl.has(id) {
					markIl(fast.a)
				}

			case ndKindIlMax, ndKindIlIMax:
				id := fast.id
				if id < minIlSeen {
					minIlSeen = id
				}
				if keepIl.has(id) {
					markIl(fast.a)
					markIl(fast.b)
				}

			case ndKindIlParam:
				id := fast.id
				if id < minIlSeen {
					minIlSeen = id
				}
				if keepIl.has(id) {
					markIn(fast.a)
				}

			case ndKindIeBVar:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}

			case ndKindIeSort:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) {
					markIl(fast.a)
				}

			case ndKindIeConst:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) {
					markIn(fast.a)
					markDecl(fast.a)
					for _, u := range fast.ints {
						markIl(u)
					}
				}

			case ndKindIeApp:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) {
					markIe(fast.a)
					markIe(fast.b)
				}

			case ndKindIeLam, ndKindIeForallE:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) {
					markIn(fast.a)
					markIe(fast.b)
					markIe(fast.c)
				}

			case ndKindIeLetE:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) {
					markIn(fast.a)
					markIe(fast.b)
					markIe(fast.c)
					markIe(fast.d)
				}

			case ndKindIeProj:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) {
					markIn(fast.a)
					markDecl(fast.a)
					markIe(fast.c)
				}

			case ndKindIeNatVal:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) && natDeclNameID > 0 {
					markDecl(natDeclNameID)
				}

			case ndKindIeStrVal:
				id := fast.id
				if id < minIeSeen {
					minIeSeen = id
				}
				if keepIe.has(id) && strDeclNameID > 0 {
					markDecl(strDeclNameID)
				}

			case ndKindAxiom:
				nm := fast.a
				if keepDeclName.has(nm) {
					markIn(nm)
					for _, lp := range fast.ints {
						markIn(lp)
					}
					markIe(fast.b)
				}
				declSeen.set(nm)

			case ndKindQuot:
				nm := fast.a
				if keepDeclName.has(nm) {
					markIn(nm)
					for _, lp := range fast.ints {
						markIn(lp)
					}
					markIe(fast.b)
					for _, qn := range quotNames {
						markDecl(qn)
					}
				}
				declSeen.set(nm)

			case ndKindDef, ndKindOpaque, ndKindThm:
				nm := fast.a
				if keepDeclName.has(nm) {
					markIn(nm)
					for _, lp := range fast.ints {
						markIn(lp)
					}
					for _, a := range fast.allInts {
						markIn(a)
						markDecl(a)
					}
					markIe(fast.b)
					markIe(fast.c)
				}
				declSeen.set(nm)
			}
			return nil
		})
		rep.PassesExecuted++
		if visitErr != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-2 reverse sweep %d: %v", sweep, visitErr))
			rep.PeakRSSBytes = currentPeakRSSBytes()
			return rep
		}
		if lateBackEdges == 0 {
			converged = true
			break
		}
	}
	if !converged {
		rep.Violations = append(rep.Violations, fmt.Sprintf("pass-2 reverse closure failed to reach fixpoint within %d sweeps", maxReverseSweeps))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}

	// Free temporary Pass-2 bitsets before building rank1 prefix tables.
	declSeen = nil
	isDeclName = nil

	// ---------------- Succinct O(1) rank1 Index Construction ----------------
	rankIn := BuildRank1Index(keepIn)
	rankIl := BuildRank1Index(keepIl)
	rankIe := BuildRank1Index(keepIe)

	rep.SlicedNames = rankIn.Total()
	rep.SlicedLevels = rankIl.Total()
	rep.SlicedExprs = rankIe.Total()

	if opts.MaxExprBudget > 0 && rep.SlicedExprs > opts.MaxExprBudget {
		rep.WithinArenaBudget = false
		rep.Violations = append(rep.Violations, fmt.Sprintf("EXCEEDS_CON_RON_ARENA_BUDGET: sliced_exprs=%d > max_expr_budget=%d", rep.SlicedExprs, opts.MaxExprBudget))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}

	ieBase := 0
	if minIeID > 0 {
		ieBase = minIeID
	}
	mapIn := func(id int) int {
		if id <= 0 {
			return 0
		}
		return rankIn.Rank1(id) + 1
	}
	mapIl := func(id int) int {
		if id <= 0 {
			return 0
		}
		return rankIl.Rank1(id) + 1
	}
	mapIe := func(id int) int {
		return ieBase + rankIe.Rank1(id)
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

	// ---------------- Pass 3: Forward Streaming rank1 Re-indexed Emission ----------------
	if dir := filepath.Dir(opts.OutputPath); dir != "" && dir != "." {
		if mkErr := os.MkdirAll(dir, 0o755); mkErr != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("create output dir: %v", mkErr))
			rep.PeakRSSBytes = currentPeakRSSBytes()
			return rep
		}
	}
	if _, seekErr := inFile.Seek(0, io.SeekStart); seekErr != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("seek input for pass-3: %v", seekErr))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}

	outFile, err := os.Create(opts.OutputPath)
	if err != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("create output export: %v", err))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}
	hasher := sha256.New()
	bw := bufio.NewWriterSize(io.MultiWriter(outFile, hasher), 1024*1024)
	reader3 := bufio.NewReaderSize(inFile, streamReadChunkBytes)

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

	emitScratch := make([]byte, 0, 1024)
	lineNum = 0
	for {
		raw, rErr := readNDJSONLine(reader3)
		if rErr == io.EOF && len(raw) == 0 {
			break
		}
		if rErr != nil && rErr != io.EOF {
			_ = outFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-3 read line %d: %v", lineNum+1, rErr))
			rep.PeakRSSBytes = currentPeakRSSBytes()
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

		if sErr := scanNDJSONLine(raw, &fast, false); sErr != nil {
			_ = outFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-3 parse line %d: %v", curLine+1, sErr))
			rep.PeakRSSBytes = currentPeakRSSBytes()
			return rep
		}

		// Quick filter before any serialization or JSON fallback!
		var keepThis bool
		switch fast.kind {
		case ndKindMeta:
			keepThis = true
		case ndKindInStr, ndKindInNum:
			keepThis = keepIn.has(fast.id)
		case ndKindIlSucc, ndKindIlMax, ndKindIlIMax, ndKindIlParam:
			keepThis = keepIl.has(fast.id)
		case ndKindIeBVar, ndKindIeSort, ndKindIeConst, ndKindIeApp, ndKindIeLam, ndKindIeForallE, ndKindIeLetE, ndKindIeProj, ndKindIeNatVal, ndKindIeStrVal, ndKindIeMData:
			keepThis = keepIe.has(fast.id)
		case ndKindAxiom, ndKindDef, ndKindOpaque, ndKindThm, ndKindQuot:
			keepThis = keepDeclName.has(fast.a)
		default:
			// inductive or fallback: check via json.Unmarshal below
			keepThis = true
		}

		if !keepThis {
			if rErr == io.EOF {
				break
			}
			continue
		}

		var wErr error
		if fast.kind == ndKindMeta {
			if _, wErr = bw.Write(raw); wErr == nil {
				wErr = bw.WriteByte('\n')
				rep.OutputBytes += int64(len(raw) + 1)
				rep.OutputLines++
			}
		} else if buf, ok := emitFastLine(emitScratch, raw, &fast, mapIn, mapIl, mapIe); ok {
			emitScratch = buf
			if _, wErr = bw.Write(buf); wErr == nil {
				rep.OutputBytes += int64(len(buf))
				rep.OutputLines++
			}
		} else {
			var rec ndLine
			if uErr := json.Unmarshal(raw, &rec); uErr != nil {
				_ = outFile.Close()
				rep.Violations = append(rep.Violations, fmt.Sprintf("pass-3 json line %d: %v", curLine+1, uErr))
				rep.PeakRSSBytes = currentPeakRSSBytes()
				return rep
			}
			switch {
			case len(rec.Meta) > 0:
				if _, wErr = bw.Write(raw); wErr == nil {
					wErr = bw.WriteByte('\n')
					rep.OutputBytes += int64(len(raw) + 1)
					rep.OutputLines++
				}
			case rec.In != nil:
				if keepIn.has(*rec.In) {
					newID := mapIn(*rec.In)
					if rec.Str != nil {
						wErr = writeRec(struct {
							Str ndNameStr `json:"str"`
							In  int       `json:"in"`
						}{Str: ndNameStr{Pre: mapIn(rec.Str.Pre), Str: rec.Str.Str}, In: newID})
					} else if rec.Num != nil {
						wErr = writeRec(struct {
							Num ndNameNum `json:"num"`
							In  int       `json:"in"`
						}{Num: ndNameNum{Pre: mapIn(rec.Num.Pre), I: rec.Num.I}, In: newID})
					}
				}
			case rec.Il != nil:
				if keepIl.has(*rec.Il) {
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
				if keepIe.has(*rec.Ie) {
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
						}{Lam: ndExprBinder{Name: mapIn(rec.Lam.Name), Type: mapIe(rec.Lam.Type), Body: mapIe(rec.Lam.Body), BinderInfo: rec.Lam.BinderInfo}, Ie: newID})
					case rec.ForallE != nil:
						wErr = writeRec(struct {
							ForallE ndExprBinder `json:"forallE"`
							Ie      int          `json:"ie"`
						}{ForallE: ndExprBinder{Name: mapIn(rec.ForallE.Name), Type: mapIe(rec.ForallE.Type), Body: mapIe(rec.ForallE.Body), BinderInfo: rec.ForallE.BinderInfo}, Ie: newID})
					case rec.LetE != nil:
						wErr = writeRec(struct {
							LetE ndExprLet `json:"letE"`
							Ie   int       `json:"ie"`
						}{LetE: ndExprLet{Name: mapIn(rec.LetE.Name), Type: mapIe(rec.LetE.Type), Value: mapIe(rec.LetE.Value), Body: mapIe(rec.LetE.Body), Nondep: rec.LetE.Nondep}, Ie: newID})
					case rec.Proj != nil:
						wErr = writeRec(struct {
							Proj ndExprProj `json:"proj"`
							Ie   int        `json:"ie"`
						}{Proj: ndExprProj{TypeName: mapIn(rec.Proj.TypeName), Idx: rec.Proj.Idx, Struct: mapIe(rec.Proj.Struct)}, Ie: newID})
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
			case rec.Axiom != nil:
				if keepDeclName.has(rec.Axiom.Name) {
					ax := *rec.Axiom
					ax.Name = mapIn(ax.Name)
					ax.LevelParams = mapInSlice(ax.LevelParams)
					ax.Type = mapIe(ax.Type)
					wErr = writeRec(struct {
						Axiom ndAxiom `json:"axiom"`
					}{Axiom: ax})
					rep.SlicedDecls++
				}
			case rec.Def != nil:
				if keepDeclName.has(rec.Def.Name) {
					df := *rec.Def
					df.Name = mapIn(df.Name)
					df.LevelParams = mapInSlice(df.LevelParams)
					df.Type = mapIe(df.Type)
					df.Value = mapIe(df.Value)
					df.All = mapInSlice(df.All)
					wErr = writeRec(struct {
						Def ndDef `json:"def"`
					}{Def: df})
					rep.SlicedDecls++
				}
			case rec.Opaque != nil:
				if keepDeclName.has(rec.Opaque.Name) {
					op := *rec.Opaque
					op.Name = mapIn(op.Name)
					op.LevelParams = mapInSlice(op.LevelParams)
					op.Type = mapIe(op.Type)
					op.Value = mapIe(op.Value)
					op.All = mapInSlice(op.All)
					wErr = writeRec(struct {
						Opaque ndOpaque `json:"opaque"`
					}{Opaque: op})
					rep.SlicedDecls++
				}
			case rec.Thm != nil:
				if keepDeclName.has(rec.Thm.Name) {
					th := *rec.Thm
					th.Name = mapIn(th.Name)
					th.LevelParams = mapInSlice(th.LevelParams)
					th.Type = mapIe(th.Type)
					th.Value = mapIe(th.Value)
					th.All = mapInSlice(th.All)
					wErr = writeRec(struct {
						Thm ndThm `json:"thm"`
					}{Thm: th})
					rep.SlicedDecls++
				}
			case rec.Quot != nil:
				if keepDeclName.has(rec.Quot.Name) {
					qt := *rec.Quot
					qt.Name = mapIn(qt.Name)
					qt.LevelParams = mapInSlice(qt.LevelParams)
					qt.Type = mapIe(qt.Type)
					wErr = writeRec(struct {
						Quot ndQuot `json:"quot"`
					}{Quot: qt})
					rep.SlicedDecls++
				}
			case rec.Inductive != nil:
				kept := false
				for _, iv := range rec.Inductive.Types {
					if keepDeclName.has(iv.Name) {
						kept = true
						break
					}
				}
				if !kept {
					for _, cv := range rec.Inductive.Ctors {
						if keepDeclName.has(cv.Name) {
							kept = true
							break
						}
					}
				}
				if !kept {
					for _, rv := range rec.Inductive.Recs {
						if keepDeclName.has(rv.Name) {
							kept = true
							break
						}
					}
				}
				if kept {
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
					rep.SlicedDecls++
				}
			}
		}

		if wErr != nil {
			_ = outFile.Close()
			rep.Violations = append(rep.Violations, fmt.Sprintf("pass-3 write line %d: %v", curLine+1, wErr))
			rep.PeakRSSBytes = currentPeakRSSBytes()
			return rep
		}
		if rErr == io.EOF {
			break
		}
	}
	rep.PassesExecuted++

	if fErr := bw.Flush(); fErr != nil {
		_ = outFile.Close()
		rep.Violations = append(rep.Violations, fmt.Sprintf("flush output export: %v", fErr))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}
	if cErr := outFile.Close(); cErr != nil {
		rep.Violations = append(rep.Violations, fmt.Sprintf("close output export: %v", cErr))
		rep.PeakRSSBytes = currentPeakRSSBytes()
		return rep
	}

	rep.OutputSHA256 = hex.EncodeToString(hasher.Sum(nil))
	rep.PeakRSSBytes = currentPeakRSSBytes()
	rep.OK = true
	rep.Verdict = "PASS"
	return rep
}

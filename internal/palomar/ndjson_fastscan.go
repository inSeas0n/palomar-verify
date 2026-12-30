package palomar

import (
	"bytes"
	"encoding/json"
	"fmt"
	"strconv"
)

// ndRecKind identifies the top-level lean4export v3.1.0 NDJSON record kind.
type ndRecKind uint8

const (
	ndKindUnknown ndRecKind = iota
	ndKindMeta
	ndKindInStr
	ndKindInNum
	ndKindIlSucc
	ndKindIlMax
	ndKindIlIMax
	ndKindIlParam
	ndKindIeBVar
	ndKindIeSort
	ndKindIeConst
	ndKindIeApp
	ndKindIeLam
	ndKindIeForallE
	ndKindIeLetE
	ndKindIeProj
	ndKindIeNatVal
	ndKindIeStrVal
	ndKindIeMData
	ndKindAxiom
	ndKindDef
	ndKindOpaque
	ndKindThm
	ndKindQuot
	ndKindInductive
)

// ndFastRec is a reusable, zero-allocation decoded representation of a single
// lean4export v3.1.0 NDJSON line. Slices inside ndFastRec are reset via [:0]
// between lines and slice offsets reference the caller's line []byte buffer.
type ndFastRec struct {
	kind ndRecKind

	// Primary table ID (in, il, or ie) or declaration name ID (axiom/def/opaque/thm/quot).
	id int

	// Compact integer payload fields:
	//   in/str, in/num:  a=pre, i64=num.i
	//   il/succ:         a=succ
	//   il/max, imax:    a=arr[0], b=arr[1]
	//   il/param:        a=param
	//   ie/bvar:         a=bvar
	//   ie/sort:         a=sort
	//   ie/const:        a=name, ints=us
	//   ie/app:          a=fn, b=arg
	//   ie/lam, forallE: a=name, b=type, c=body, strStart..strEnd=binderInfo
	//   ie/letE:         a=name, b=type, c=value, d=body, flag=nondep
	//   ie/proj:         a=typeName, b=idx, c=struct
	//   ie/natVal,strVal: strStart..strEnd=literal
	//   axiom, quot:     a=name, b=type, flag=isUnsafe, ints=levelParams, strStart..strEnd=quot.kind
	//   def, opaque,thm: a=name, b=type, c=value, flag=isUnsafe, ints=levelParams, allInts=all
	a, b, c, d int
	i64        int64
	flag       bool

	// Raw string payload slice bounds into caller's line buffer (excluding quotes).
	strStart     int
	strEnd       int
	strHasEscape bool

	// Reusable int slices (zero alloc after warmup).
	ints    []int // const.us or decl.levelParams
	allInts []int // decl.all

	// True when the record requires encoding/json fallback (meta, mdata, inductive, or unusual escapes).
	needsJSONFallback bool
}

func (r *ndFastRec) reset() {
	r.kind = ndKindUnknown
	r.id = -1
	r.a = 0
	r.b = 0
	r.c = 0
	r.d = 0
	r.i64 = 0
	r.flag = false
	r.strStart = 0
	r.strEnd = 0
	r.strHasEscape = false
	r.ints = r.ints[:0]
	r.allInts = r.allInts[:0]
	r.needsJSONFallback = false
}

func skipWS(b []byte, pos int) int {
	for pos < len(b) {
		switch b[pos] {
		case ' ', '\t', '\r', '\n':
			pos++
		default:
			return pos
		}
	}
	return pos
}

// scanJSONString scans a JSON string starting at b[pos] == '"'.
// Returns (contentStart, contentEnd, nextPos, hasEscape, ok).
func scanJSONString(b []byte, pos int) (int, int, int, bool, bool) {
	if pos >= len(b) || b[pos] != '"' {
		return 0, 0, pos, false, false
	}
	pos++
	start := pos
	hasEsc := false
	for pos < len(b) {
		c := b[pos]
		if c == '"' {
			return start, pos, pos + 1, hasEsc, true
		}
		if c == '\\' {
			hasEsc = true
			pos += 2
			continue
		}
		pos++
	}
	return 0, 0, pos, hasEsc, false
}

// scanJSONInt scans a base-10 signed integer starting at b[pos].
func scanJSONInt(b []byte, pos int) (int, int, bool) {
	v, next, ok := scanJSONInt64(b, pos)
	return int(v), next, ok
}

func scanJSONInt64(b []byte, pos int) (int64, int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) {
		return 0, pos, false
	}
	neg := false
	if b[pos] == '-' {
		neg = true
		pos++
		if pos >= len(b) {
			return 0, pos, false
		}
	}
	if b[pos] < '0' || b[pos] > '9' {
		return 0, pos, false
	}
	var val int64
	for pos < len(b) {
		c := b[pos]
		if c < '0' || c > '9' {
			break
		}
		val = val*10 + int64(c-'0')
		pos++
	}
	if neg {
		val = -val
	}
	return val, pos, true
}

func scanJSONBool(b []byte, pos int) (bool, int, bool) {
	pos = skipWS(b, pos)
	if pos+4 <= len(b) && b[pos] == 't' && b[pos+1] == 'r' && b[pos+2] == 'u' && b[pos+3] == 'e' {
		return true, pos + 4, true
	}
	if pos+5 <= len(b) && b[pos] == 'f' && b[pos+1] == 'a' && b[pos+2] == 'l' && b[pos+3] == 's' && b[pos+4] == 'e' {
		return false, pos + 5, true
	}
	return false, pos, false
}

// skipJSONValue advances past any valid JSON value (string, number, object, array, bool, null).
func skipJSONValue(b []byte, pos int) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) {
		return pos, false
	}
	switch b[pos] {
	case '"':
		_, _, next, _, ok := scanJSONString(b, pos)
		return next, ok
	case '{', '[':
		depth := 0
		for pos < len(b) {
			switch b[pos] {
			case '"':
				_, _, next, _, ok := scanJSONString(b, pos)
				if !ok {
					return next, false
				}
				pos = next
				continue
			case '{', '[':
				depth++
			case '}', ']':
				depth--
				if depth == 0 {
					return pos + 1, true
				}
			}
			pos++
		}
		return pos, false
	default:
		start := pos
		for pos < len(b) {
			switch b[pos] {
			case ',', '}', ']', ' ', '\t', '\r', '\n':
				return pos, pos > start
			}
			pos++
		}
		return pos, pos > start
	}
}

func scanJSONIntArray(b []byte, pos int, dst []int) ([]int, int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '[' {
		return dst, pos, false
	}
	pos = skipWS(b, pos+1)
	if pos < len(b) && b[pos] == ']' {
		return dst, pos + 1, true
	}
	for pos < len(b) {
		v, next, ok := scanJSONInt(b, pos)
		if !ok {
			return dst, next, false
		}
		dst = append(dst, v)
		pos = skipWS(b, next)
		if pos >= len(b) {
			return dst, pos, false
		}
		if b[pos] == ']' {
			return dst, pos + 1, true
		}
		if b[pos] != ',' {
			return dst, pos, false
		}
		pos = skipWS(b, pos+1)
	}
	return dst, pos, false
}

func scanJSONIntPair(b []byte, pos int) (int, int, int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '[' {
		return 0, 0, pos, false
	}
	v0, pos, ok := scanJSONInt(b, pos+1)
	if !ok {
		return 0, 0, pos, false
	}
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != ',' {
		return 0, 0, pos, false
	}
	v1, pos, ok := scanJSONInt(b, pos+1)
	if !ok {
		return 0, 0, pos, false
	}
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != ']' {
		return 0, 0, pos, false
	}
	return v0, v1, pos + 1, true
}

func bytesEqLit(b []byte, s string) bool {
	if len(b) != len(s) {
		return false
	}
	for i := 0; i < len(s); i++ {
		if b[i] != s[i] {
			return false
		}
	}
	return true
}

func expectColon(b []byte, pos int) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != ':' {
		return pos, false
	}
	return skipWS(b, pos+1), true
}

// scanNDJSONLine parses one lean4export v3.1.0 NDJSON line into rec with zero heap
// allocations on hot in/il/ie/axiom/def/opaque/thm/quot lines. If pass1Only is true,
// ie and il bodies are skipped in O(len) after recording their tag and integer ID.
func scanNDJSONLine(line []byte, rec *ndFastRec, pass1Only bool) error {
	rec.reset()
	pos := skipWS(line, 0)
	if pos >= len(line) || line[pos] != '{' {
		return fmt.Errorf("expected '{'")
	}
	pos = skipWS(line, pos+1)
	if pos < len(line) && line[pos] == '}' {
		return nil
	}

	var hasIn, hasIl, hasIe bool
	var tagID int

	for pos < len(line) {
		ks, ke, next, hasEsc, ok := scanJSONString(line, pos)
		if !ok {
			return fmt.Errorf("invalid key string at %d", pos)
		}
		if hasEsc {
			rec.needsJSONFallback = true
			return nil
		}
		key := line[ks:ke]
		pos, ok = expectColon(line, next)
		if !ok {
			return fmt.Errorf("expected ':' after key %q", string(key))
		}

		switch len(key) {
		case 2:
			switch {
			case bytesEqLit(key, "in"):
				v, npos, iok := scanJSONInt(line, pos)
				if !iok {
					return fmt.Errorf("invalid in id")
				}
				hasIn = true
				tagID = v
				pos = npos
			case bytesEqLit(key, "il"):
				v, npos, iok := scanJSONInt(line, pos)
				if !iok {
					return fmt.Errorf("invalid il id")
				}
				hasIl = true
				tagID = v
				pos = npos
			case bytesEqLit(key, "ie"):
				v, npos, iok := scanJSONInt(line, pos)
				if !iok {
					return fmt.Errorf("invalid ie id")
				}
				hasIe = true
				tagID = v
				pos = npos
			default:
				npos, sok := skipJSONValue(line, pos)
				if !sok {
					return fmt.Errorf("invalid value for key %q", string(key))
				}
				pos = npos
			}

		case 3:
			switch {
			case bytesEqLit(key, "str"):
				rec.kind = ndKindInStr
				npos, pok := scanSubInStr(line, pos, rec)
				if !pok {
					return fmt.Errorf("invalid str object")
				}
				pos = npos
			case bytesEqLit(key, "num"):
				rec.kind = ndKindInNum
				npos, pok := scanSubInNum(line, pos, rec)
				if !pok {
					return fmt.Errorf("invalid num object")
				}
				pos = npos
			case bytesEqLit(key, "max"):
				rec.kind = ndKindIlMax
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid max value")
					}
					pos = npos
				} else {
					v0, v1, npos, pok := scanJSONIntPair(line, pos)
					if !pok {
						return fmt.Errorf("invalid max pair")
					}
					rec.a, rec.b = v0, v1
					pos = npos
				}
			case bytesEqLit(key, "app"):
				rec.kind = ndKindIeApp
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid app value")
					}
					pos = npos
				} else {
					npos, pok := scanSubApp(line, pos, rec)
					if !pok {
						return fmt.Errorf("invalid app object")
					}
					pos = npos
				}
			case bytesEqLit(key, "lam"):
				rec.kind = ndKindIeLam
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid lam value")
					}
					pos = npos
				} else {
					npos, pok := scanSubBinder(line, pos, rec)
					if !pok {
						return fmt.Errorf("invalid lam object")
					}
					pos = npos
				}
			case bytesEqLit(key, "def"):
				rec.kind = ndKindDef
				npos, pok := scanSubDecl(line, pos, rec, true)
				if !pok {
					return fmt.Errorf("invalid def object")
				}
				pos = npos
			case bytesEqLit(key, "thm"):
				rec.kind = ndKindThm
				npos, pok := scanSubDecl(line, pos, rec, true)
				if !pok {
					return fmt.Errorf("invalid thm object")
				}
				pos = npos
			default:
				npos, sok := skipJSONValue(line, pos)
				if !sok {
					return fmt.Errorf("invalid value")
				}
				pos = npos
			}

		case 4:
			switch {
			case bytesEqLit(key, "meta"):
				rec.kind = ndKindMeta
				rec.needsJSONFallback = true
				return nil
			case bytesEqLit(key, "succ"):
				rec.kind = ndKindIlSucc
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid succ")
					}
					pos = npos
				} else {
					v, npos, iok := scanJSONInt(line, pos)
					if !iok {
						return fmt.Errorf("invalid succ int")
					}
					rec.a = v
					pos = npos
				}
			case bytesEqLit(key, "imax"):
				rec.kind = ndKindIlIMax
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid imax")
					}
					pos = npos
				} else {
					v0, v1, npos, pok := scanJSONIntPair(line, pos)
					if !pok {
						return fmt.Errorf("invalid imax pair")
					}
					rec.a, rec.b = v0, v1
					pos = npos
				}
			case bytesEqLit(key, "bvar"):
				rec.kind = ndKindIeBVar
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid bvar")
					}
					pos = npos
				} else {
					v, npos, iok := scanJSONInt(line, pos)
					if !iok {
						return fmt.Errorf("invalid bvar int")
					}
					rec.a = v
					pos = npos
				}
			case bytesEqLit(key, "sort"):
				rec.kind = ndKindIeSort
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid sort")
					}
					pos = npos
				} else {
					v, npos, iok := scanJSONInt(line, pos)
					if !iok {
						return fmt.Errorf("invalid sort int")
					}
					rec.a = v
					pos = npos
				}
			case bytesEqLit(key, "letE"):
				rec.kind = ndKindIeLetE
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid letE")
					}
					pos = npos
				} else {
					npos, pok := scanSubLetE(line, pos, rec)
					if !pok {
						return fmt.Errorf("invalid letE object")
					}
					pos = npos
				}
			case bytesEqLit(key, "proj"):
				rec.kind = ndKindIeProj
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid proj")
					}
					pos = npos
				} else {
					npos, pok := scanSubProj(line, pos, rec)
					if !pok {
						return fmt.Errorf("invalid proj object")
					}
					pos = npos
				}
			case bytesEqLit(key, "quot"):
				rec.kind = ndKindQuot
				npos, pok := scanSubDecl(line, pos, rec, false)
				if !pok {
					return fmt.Errorf("invalid quot object")
				}
				pos = npos
			default:
				npos, sok := skipJSONValue(line, pos)
				if !sok {
					return fmt.Errorf("invalid value")
				}
				pos = npos
			}

		case 5:
			switch {
			case bytesEqLit(key, "param"):
				rec.kind = ndKindIlParam
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid param")
					}
					pos = npos
				} else {
					v, npos, iok := scanJSONInt(line, pos)
					if !iok {
						return fmt.Errorf("invalid param int")
					}
					rec.a = v
					pos = npos
				}
			case bytesEqLit(key, "const"):
				rec.kind = ndKindIeConst
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid const")
					}
					pos = npos
				} else {
					npos, pok := scanSubConst(line, pos, rec)
					if !pok {
						return fmt.Errorf("invalid const object")
					}
					pos = npos
				}
			case bytesEqLit(key, "mdata"):
				rec.kind = ndKindIeMData
				rec.needsJSONFallback = true
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid mdata")
					}
					pos = npos
				} else {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid mdata")
					}
					pos = npos
				}
			case bytesEqLit(key, "axiom"):
				rec.kind = ndKindAxiom
				npos, pok := scanSubDecl(line, pos, rec, false)
				if !pok {
					return fmt.Errorf("invalid axiom object")
				}
				pos = npos
			default:
				npos, sok := skipJSONValue(line, pos)
				if !sok {
					return fmt.Errorf("invalid value")
				}
				pos = npos
			}

		case 6:
			switch {
			case bytesEqLit(key, "natVal"):
				rec.kind = ndKindIeNatVal
				ss, se, npos, esc, sok := scanJSONString(line, pos)
				if !sok {
					return fmt.Errorf("invalid natVal string")
				}
				rec.strStart, rec.strEnd, rec.strHasEscape = ss, se, esc
				pos = npos
			case bytesEqLit(key, "strVal"):
				rec.kind = ndKindIeStrVal
				ss, se, npos, esc, sok := scanJSONString(line, pos)
				if !sok {
					return fmt.Errorf("invalid strVal string")
				}
				rec.strStart, rec.strEnd, rec.strHasEscape = ss, se, esc
				pos = npos
			case bytesEqLit(key, "opaque"):
				rec.kind = ndKindOpaque
				npos, pok := scanSubDecl(line, pos, rec, true)
				if !pok {
					return fmt.Errorf("invalid opaque object")
				}
				pos = npos
			default:
				npos, sok := skipJSONValue(line, pos)
				if !sok {
					return fmt.Errorf("invalid value")
				}
				pos = npos
			}

		case 7:
			if bytesEqLit(key, "forallE") {
				rec.kind = ndKindIeForallE
				if pass1Only {
					npos, sok := skipJSONValue(line, pos)
					if !sok {
						return fmt.Errorf("invalid forallE")
					}
					pos = npos
				} else {
					npos, pok := scanSubBinder(line, pos, rec)
					if !pok {
						return fmt.Errorf("invalid forallE object")
					}
					pos = npos
				}
			} else {
				npos, sok := skipJSONValue(line, pos)
				if !sok {
					return fmt.Errorf("invalid value")
				}
				pos = npos
			}

		case 9:
			if bytesEqLit(key, "inductive") {
				rec.kind = ndKindInductive
				rec.needsJSONFallback = true
				return nil
			}
			npos, sok := skipJSONValue(line, pos)
			if !sok {
				return fmt.Errorf("invalid value")
			}
			pos = npos

		default:
			npos, sok := skipJSONValue(line, pos)
			if !sok {
				return fmt.Errorf("invalid value")
			}
			pos = npos
		}

		pos = skipWS(line, pos)
		if pos >= len(line) {
			return fmt.Errorf("unexpected EOF in object")
		}
		if line[pos] == '}' {
			break
		}
		if line[pos] != ',' {
			return fmt.Errorf("expected ',' or '}' at %d", pos)
		}
		pos = skipWS(line, pos+1)
	}

	if hasIn || hasIl || hasIe {
		rec.id = tagID
	}
	return nil
}

func scanSubInStr(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "pre"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "str"):
			ss, se, npos, esc, sok := scanJSONString(b, pos)
			if !sok {
				return npos, false
			}
			rec.strStart, rec.strEnd, rec.strHasEscape = ss, se, esc
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubInNum(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "pre"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "i"):
			v, npos, iok := scanJSONInt64(b, pos)
			if !iok {
				return npos, false
			}
			rec.i64 = v
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubConst(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "name"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "us"):
			var aok bool
			rec.ints, pos, aok = scanJSONIntArray(b, pos, rec.ints[:0])
			if !aok {
				return pos, false
			}
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubApp(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "fn"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "arg"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.b = v
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubBinder(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "name"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "type"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.b = v
			pos = npos
		case bytesEqLit(key, "body"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.c = v
			pos = npos
		case bytesEqLit(key, "binderInfo"):
			ss, se, npos, esc, sok := scanJSONString(b, pos)
			if !sok {
				return npos, false
			}
			rec.strStart, rec.strEnd, rec.strHasEscape = ss, se, esc
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubLetE(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "name"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "type"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.b = v
			pos = npos
		case bytesEqLit(key, "value"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.c = v
			pos = npos
		case bytesEqLit(key, "body"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.d = v
			pos = npos
		case bytesEqLit(key, "nondep"):
			bv, npos, bok := scanJSONBool(b, pos)
			if !bok {
				return npos, false
			}
			rec.flag = bv
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubProj(b []byte, pos int, rec *ndFastRec) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "typeName"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			pos = npos
		case bytesEqLit(key, "idx"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.b = v
			pos = npos
		case bytesEqLit(key, "struct"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.c = v
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

func scanSubDecl(b []byte, pos int, rec *ndFastRec, hasValue bool) (int, bool) {
	pos = skipWS(b, pos)
	if pos >= len(b) || b[pos] != '{' {
		return pos, false
	}
	pos = skipWS(b, pos+1)
	for pos < len(b) && b[pos] != '}' {
		ks, ke, next, _, ok := scanJSONString(b, pos)
		if !ok {
			return pos, false
		}
		key := b[ks:ke]
		pos, ok = expectColon(b, next)
		if !ok {
			return pos, false
		}
		switch {
		case bytesEqLit(key, "name"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.a = v
			rec.id = v
			pos = npos
		case bytesEqLit(key, "type"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.b = v
			pos = npos
		case hasValue && bytesEqLit(key, "value"):
			v, npos, iok := scanJSONInt(b, pos)
			if !iok {
				return npos, false
			}
			rec.c = v
			pos = npos
		case bytesEqLit(key, "levelParams"):
			var aok bool
			rec.ints, pos, aok = scanJSONIntArray(b, pos, rec.ints[:0])
			if !aok {
				return pos, false
			}
		case hasValue && bytesEqLit(key, "all"):
			var aok bool
			rec.allInts, pos, aok = scanJSONIntArray(b, pos, rec.allInts[:0])
			if !aok {
				return pos, false
			}
		case bytesEqLit(key, "isUnsafe"):
			bv, npos, bok := scanJSONBool(b, pos)
			if !bok {
				return npos, false
			}
			rec.flag = bv
			pos = npos
		case bytesEqLit(key, "kind"):
			ss, se, npos, esc, sok := scanJSONString(b, pos)
			if !sok {
				return npos, false
			}
			rec.strStart, rec.strEnd, rec.strHasEscape = ss, se, esc
			pos = npos
		default:
			npos, sok := skipJSONValue(b, pos)
			if !sok {
				return npos, false
			}
			pos = npos
		}
		pos = skipWS(b, pos)
		if pos < len(b) && b[pos] == ',' {
			pos = skipWS(b, pos+1)
		}
	}
	if pos >= len(b) || b[pos] != '}' {
		return pos, false
	}
	return pos + 1, true
}

// isPlainJSONSafeASCII checks whether s can be emitted directly inside JSON quotes
// with byte-for-byte identity to Go's encoding/json.Marshal (which escapes <, >, &, ", \,
// control bytes < 0x20, and certain non-ASCII sequences).
func isPlainJSONSafeASCII(s []byte) bool {
	for i := 0; i < len(s); i++ {
		c := s[i]
		if c < 0x20 || c >= 0x80 || c == '"' || c == '\\' || c == '<' || c == '>' || c == '&' {
			return false
		}
	}
	return true
}

// decodeRawString extracts the Go string from line[rec.strStart:rec.strEnd],
// using encoding/json only when escapes are present.
func decodeRawString(line []byte, rec *ndFastRec) (string, error) {
	if !rec.strHasEscape {
		return string(line[rec.strStart:rec.strEnd]), nil
	}
	var s string
	if err := json.Unmarshal(line[rec.strStart-1:rec.strEnd+1], &s); err != nil {
		return "", err
	}
	return s, nil
}

func appendIntSliceJSON(dst []byte, xs []int, mapFn func(int) int) []byte {
	dst = append(dst, '[')
	for i, v := range xs {
		if i > 0 {
			dst = append(dst, ',')
		}
		dst = strconv.AppendInt(dst, int64(mapFn(v)), 10)
	}
	dst = append(dst, ']')
	return dst
}

// emitFastLine formats a kept hot record directly into dst with zero allocations
// and byte-for-byte parity with encoding/json.Marshal of SliceNDJSONExport's wire structs.
// Returns (buf, true) when emitted via fast path, or (dst, false) when caller should
// fall back to json.Unmarshal + json.Marshal.
func emitFastLine(
	dst []byte,
	line []byte,
	rec *ndFastRec,
	mapIn func(int) int,
	mapIl func(int) int,
	mapIe func(int) int,
) ([]byte, bool) {
	if rec.needsJSONFallback {
		return dst, false
	}
	dst = dst[:0]
	switch rec.kind {
	case ndKindInStr:
		s := line[rec.strStart:rec.strEnd]
		if rec.strHasEscape || !isPlainJSONSafeASCII(s) {
			return dst, false
		}
		dst = append(dst, `{"str":{"pre":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"str":"`...)
		dst = append(dst, s...)
		dst = append(dst, `"},"in":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindInNum:
		dst = append(dst, `{"num":{"pre":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"i":`...)
		dst = strconv.AppendInt(dst, rec.i64, 10)
		dst = append(dst, `},"in":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIlSucc:
		dst = append(dst, `{"succ":`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.a)), 10)
		dst = append(dst, `,"il":`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIlMax:
		dst = append(dst, `{"max":[`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.a)), 10)
		dst = append(dst, ',')
		dst = strconv.AppendInt(dst, int64(mapIl(rec.b)), 10)
		dst = append(dst, `],"il":`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIlIMax:
		dst = append(dst, `{"imax":[`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.a)), 10)
		dst = append(dst, ',')
		dst = strconv.AppendInt(dst, int64(mapIl(rec.b)), 10)
		dst = append(dst, `],"il":`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIlParam:
		dst = append(dst, `{"param":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"il":`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeBVar:
		dst = append(dst, `{"bvar":`...)
		dst = strconv.AppendInt(dst, int64(rec.a), 10)
		dst = append(dst, `,"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeSort:
		dst = append(dst, `{"sort":`...)
		dst = strconv.AppendInt(dst, int64(mapIl(rec.a)), 10)
		dst = append(dst, `,"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeConst:
		dst = append(dst, `{"const":{"name":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"us":`...)
		dst = appendIntSliceJSON(dst, rec.ints, mapIl)
		dst = append(dst, `},"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeApp:
		dst = append(dst, `{"app":{"fn":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.a)), 10)
		dst = append(dst, `,"arg":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.b)), 10)
		dst = append(dst, `},"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeLam, ndKindIeForallE:
		bi := line[rec.strStart:rec.strEnd]
		if rec.strHasEscape || !isPlainJSONSafeASCII(bi) {
			return dst, false
		}
		if rec.kind == ndKindIeLam {
			dst = append(dst, `{"lam":{"name":`...)
		} else {
			dst = append(dst, `{"forallE":{"name":`...)
		}
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"type":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.b)), 10)
		dst = append(dst, `,"body":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.c)), 10)
		dst = append(dst, `,"binderInfo":"`...)
		dst = append(dst, bi...)
		dst = append(dst, `"},"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeLetE:
		dst = append(dst, `{"letE":{"name":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"type":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.b)), 10)
		dst = append(dst, `,"value":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.c)), 10)
		dst = append(dst, `,"body":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.d)), 10)
		dst = append(dst, `,"nondep":`...)
		if rec.flag {
			dst = append(dst, "true"...)
		} else {
			dst = append(dst, "false"...)
		}
		dst = append(dst, `},"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeProj:
		dst = append(dst, `{"proj":{"typeName":`...)
		dst = strconv.AppendInt(dst, int64(mapIn(rec.a)), 10)
		dst = append(dst, `,"idx":`...)
		dst = strconv.AppendInt(dst, int64(rec.b), 10)
		dst = append(dst, `,"struct":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.c)), 10)
		dst = append(dst, `},"ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeNatVal:
		s := line[rec.strStart:rec.strEnd]
		if rec.strHasEscape || !isPlainJSONSafeASCII(s) {
			return dst, false
		}
		dst = append(dst, `{"natVal":"`...)
		dst = append(dst, s...)
		dst = append(dst, `","ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	case ndKindIeStrVal:
		s := line[rec.strStart:rec.strEnd]
		if rec.strHasEscape || !isPlainJSONSafeASCII(s) {
			return dst, false
		}
		dst = append(dst, `{"strVal":"`...)
		dst = append(dst, s...)
		dst = append(dst, `","ie":`...)
		dst = strconv.AppendInt(dst, int64(mapIe(rec.id)), 10)
		dst = append(dst, "}\n"...)
		return dst, true

	default:
		// Declarations (axiom/def/opaque/thm/quot/inductive), mdata, and meta use
		// exact encoding/json serialization (tiny fraction of lines; guarantees 100%
		// identical formatting for hints/mdata RawMessage and complex inductive structs).
		return dst, false
	}
}

// suppress unused bytes import check if needed.
var _ = bytes.Equal

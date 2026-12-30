package palomar

import (
	"bytes"
	"context"
	"fmt"
	"math/big"
	"os/exec"
	"slices"
	"strings"
	"time"
)

// BigNat represents an arbitrary-precision non-negative Lean 4 Nat literal
// parsed cleanly from JSON integers (including >= 2^64, e.g., Curve25519 / 2^256)
// or quoted decimal strings without int64 overflow.
type BigNat struct {
	Int *big.Int
}

// NewBigNat constructs a BigNat from a non-negative int64.
func NewBigNat(v int64) *BigNat {
	return &BigNat{Int: big.NewInt(v)}
}

// NewBigNatFromString parses a non-negative base-10 integer string into a BigNat.
func NewBigNatFromString(s string) (*BigNat, bool) {
	v, ok := new(big.Int).SetString(strings.TrimSpace(s), 10)
	if !ok || v.Sign() < 0 {
		return nil, false
	}
	return &BigNat{Int: v}, true
}

// UnmarshalJSON parses arbitrarily large non-negative JSON integer literals or decimal strings.
func (b *BigNat) UnmarshalJSON(data []byte) error {
	s := strings.TrimSpace(string(data))
	if s == "" || s == "null" {
		b.Int = nil
		return nil
	}
	s = strings.Trim(s, `"`)
	v, ok := new(big.Int).SetString(s, 10)
	if !ok || v.Sign() < 0 {
		return fmt.Errorf("invalid BigNat literal %q", s)
	}
	b.Int = v
	return nil
}

// MarshalJSON emits a canonical base-10 JSON integer literal.
func (b *BigNat) MarshalJSON() ([]byte, error) {
	if b == nil || b.Int == nil {
		return []byte("null"), nil
	}
	return []byte(b.Int.String()), nil
}

func (b *BigNat) isValid() bool {
	return b != nil && b.Int != nil
}

func (b *BigNat) isZero() bool {
	return b.isValid() && b.Int.Sign() == 0
}

func (b *BigNat) String() string {
	if !b.isValid() {
		return ""
	}
	return b.Int.String()
}

var (
	bigZero           = big.NewInt(0)
	bigOne            = big.NewInt(1)
	bigTwo            = big.NewInt(2)
	bigThree          = big.NewInt(3)
	bigFiniteMaxConst = big.NewInt(256)
)

// RefutoExpr is the structured compiled-.olean Lean 4 Expr AST summary extracted
// directly from `env.constants` for Kernel #8 Refuto (arXiv:2612.29792).
type RefutoExpr struct {
	Kind         string        `json:"kind"` // top|bot|bool_lit|var|const|add|eq|lt|le|not|and|or|imp|iff|forall|exists|nat_match|ite|app|other
	Name         string        `json:"name,omitempty"`
	Binder       string        `json:"binder,omitempty"`
	BinderSort   string        `json:"binder_sort,omitempty"`
	NatVal       *BigNat       `json:"nat_val,omitempty"`
	BoolVal      *bool         `json:"bool_val,omitempty"`
	NatMatchMode string        `json:"nat_match_mode,omitempty"` // succ | wild
	Args         []*RefutoExpr `json:"args,omitempty"`
}

type k8BinderPayload struct {
	Name string `json:"name"`
	Sort string `json:"sort"`
}

type k8SpecPayload struct {
	Name    string            `json:"name"`
	Module  string            `json:"module"`
	RetSort string            `json:"ret_sort"` // Prop | Bool
	Binders []k8BinderPayload `json:"binders"`
	Body    *RefutoExpr       `json:"body"`
}

type k8PredUsePayload struct {
	Pred     string        `json:"pred"`
	Polarity string        `json:"polarity"` // pos | neg | both
	Args     []*RefutoExpr `json:"args,omitempty"`
}

type k8TheoremPayload struct {
	Name       string             `json:"name"`
	Module     string             `json:"module"`
	Binders    []k8BinderPayload  `json:"binders"`
	Hypotheses []*RefutoExpr      `json:"hypotheses"`
	Conclusion *RefutoExpr        `json:"conclusion"`
	PredUses   []k8PredUsePayload `json:"pred_uses"`
}

// k8LeanExtractorSnippet defines pure-Lean compiled-.olean Expr AST extraction
// helpers embedded directly inside the isolated Phase-2 inspector script so
// K6 + K7 + K8 share a single read-only `importModules` environment load.
const k8LeanExtractorSnippet = `
def k8CliDriverLeaves : List String := [
  "EmitGoldenVectors", "Main", "ExporterMain", "MathlibExporter",
  "NativeAU", "CLI", "Driver", "DumpGolden", "BenchMain",
  "Challenge", "VerifyAxioms", "CertAxioms", "Axioms"
]

def k8IsDriverOrChallengeMod (modStr : String) : Bool :=
  match (modStr.splitOn ".").reverse with
  | last :: _ => k8CliDriverLeaves.contains last || last.startsWith "Emit"
  | [] => false

def k8IsAuxDeclName (n : Name) : Bool :=
  let s := toString n
  let leaf := match n with | .str _ b => b | _ => s
  n.isInternal ||
  ((s.splitOn ".match_").length > 1) ||
  ((s.splitOn "._unsafe_rec").length > 1) ||
  ((s.splitOn "._proof_").length > 1) ||
  ((s.splitOn "._cstage").length > 1) ||
  ((s.splitOn "._closed_").length > 1) ||
  ((s.splitOn "._sunfold").length > 1) ||
  s.endsWith ".beq" || s.endsWith ".decEq" || s.endsWith ".ctorIdx" ||
  s.endsWith ".ctorIdx._impl" || s.endsWith ".noConfusion" ||
  s.endsWith ".noConfusionType" || s.endsWith ".sizeOf_spec" ||
  s.endsWith ".injEq" || s.endsWith ".rec" || s.endsWith ".recOn" ||
  s.endsWith ".casesOn" || s.endsWith ".below" || s.endsWith ".brecOn" ||
  s.endsWith ".ofNat" || s.endsWith ".toCtorIdx" ||
  leaf.startsWith "inst"

def k8ReturnSort (fuel : Nat) (e : Expr) : Option String :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match e.consumeMData with
    | .forallE _ _ body _ => k8ReturnSort fuel' body
    | .sort l => if l.isZero then some "Prop" else none
    | .const n _ => if n == ` + "`Bool" + ` then some "Bool" else none
    | _ => none

def k8SortName (e : Expr) : String :=
  match e.consumeMData.getAppFn.consumeMData with
  | .const n _ => toString n
  | .sort l => if l.isZero then "Prop" else "Type"
  | .forallE _ _ _ _ => "Fn"
  | _ => "Other"

def k8IsPropExpr (env : Environment) (fuel : Nat) (e : Expr) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    let e := e.consumeMData
    match e with
    | .forallE _ _ body _ => k8IsPropExpr env fuel' body
    | _ =>
      match e.getAppFn.consumeMData with
      | .const c _ =>
        if c == ` + "`True" + ` || c == ` + "`False" + ` || c == ` + "`Eq" + ` || c == ` + "`Ne" + ` ||
           c == ` + "`LT.lt" + ` || c == ` + "`LE.le" + ` || c == ` + "`GT.gt" + ` || c == ` + "`GE.ge" + ` ||
           c == ` + "`Nat.lt" + ` || c == ` + "`Nat.le" + ` || c == ` + "`Not" + ` || c == ` + "`And" + ` ||
           c == ` + "`Or" + ` || c == ` + "`Iff" + ` || c == ` + "`Exists" + ` || c == ` + "`Nonempty" + ` then
          true
        else
          match env.find? c with
          | some ci => k8ReturnSort 32 ci.type == some "Prop"
          | none => false
      | _ => false

def k8FreshBinder (n : Name) (ctx : List String) : String :=
  let raw := toString n.eraseMacroScopes
  let base := if raw == "" || raw == "[anonymous]" || raw == "_" then "v" else raw
  if ctx.contains base then base ++ "_" ++ toString ctx.length else base

def k8IsNatZeroMatcher (env : Environment) (fnName : Name) : Option String :=
  if fnName == ` + "`Nat.casesOn" + ` then some "succ"
  else if ((toString fnName).splitOn ".match_").length > 1 then
    match env.find? fnName with
    | some (.defnInfo di) =>
      match di.type with
      | .forallE _ (.forallE _ (.const ` + "`Nat" + ` _) (.sort _) _)
          (.forallE _ (.const ` + "`Nat" + ` _)
            (.forallE _ (.forallE _ (.const ` + "`Unit" + ` _) _ _)
              (.forallE _ (.forallE _ (.const ` + "`Nat" + ` _) h2Body _) _ _) _) _) _ =>
        let used := di.value.getUsedConstants.toList
        if used.any (fun u => u == ` + "`Nat.casesOn" + `) || h2Body.getUsedConstants.toList.any (fun u => u == ` + "`Nat.succ" + `) then
          some "succ"
        else if used.any (fun u => u == ` + "`dite" + ` || u == ` + "`ite" + `) then
          some "wild"
        else
          none
      | _ => none
    | _ => none
  else none

def k8IsTrackedSpec (env : Environment) (n : Name) : Bool :=
  let modStr := moduleNameOf env n
  if isInitModule modStr || isVendorModule modStr || isProofModule modStr || isBugInjectionModule modStr || k8IsDriverOrChallengeMod modStr || k8IsAuxDeclName n then
    false
  else
    match env.find? n with
    | some (.defnInfo di) =>
      match k8ReturnSort 32 di.type with
      | some _ => true
      | none => false
    | _ => false

def k8JsonNode (kind : String) (fields : List String) : String :=
  "{" ++ String.intercalate "," (("\"kind\":" ++ jsonEscape kind) :: fields) ++ "}"

def k8JsonNatConst (n : Nat) : String :=
  k8JsonNode "const" ["\"name\":" ++ jsonEscape (toString n), "\"nat_val\":" ++ toString n]

def k8EncodeExpr (env : Environment) (fuel : Nat) (ctx : List String) (e : Expr) : String :=
  match fuel with
  | 0 => k8JsonNode "other" []
  | fuel' + 1 =>
    let e := e.consumeMData
    match e with
    | .bvar idx =>
      match ctx[idx]? with
      | some nm => k8JsonNode "var" ["\"name\":" ++ jsonEscape nm]
      | none => k8JsonNode "var" ["\"name\":" ++ jsonEscape ("bv" ++ toString idx)]
    | .lit (.natVal n) => k8JsonNatConst n
    | .letE _ _ val body _ =>
      k8EncodeExpr env fuel' ctx (body.instantiate1 val)
    | .forallE n dom body _ =>
      if k8IsPropExpr env 12 dom then
        let lhs := k8EncodeExpr env fuel' ctx dom
        let bn := k8FreshBinder n ctx
        let rhs := k8EncodeExpr env fuel' (bn :: ctx) body
        k8JsonNode "imp" ["\"args\":[" ++ lhs ++ "," ++ rhs ++ "]"]
      else
        let bn := k8FreshBinder n ctx
        let bs := k8SortName dom
        let bJson := k8EncodeExpr env fuel' (bn :: ctx) body
        k8JsonNode "forall" ["\"binder\":" ++ jsonEscape bn, "\"binder_sort\":" ++ jsonEscape bs, "\"args\":[" ++ bJson ++ "]"]
    | .const n _ =>
      if n == ` + "`True" + ` then k8JsonNode "top" []
      else if n == ` + "`False" + ` then k8JsonNode "bot" []
      else if n == ` + "`Bool.true" + ` then k8JsonNode "bool_lit" ["\"bool_val\":true"]
      else if n == ` + "`Bool.false" + ` then k8JsonNode "bool_lit" ["\"bool_val\":false"]
      else if n == ` + "`Nat.zero" + ` then k8JsonNatConst 0
      else if k8IsTrackedSpec env n then k8JsonNode "app" ["\"name\":" ++ jsonEscape (toString n), "\"args\":[]"]
      else k8JsonNode "const" ["\"name\":" ++ jsonEscape (toString n)]
    | .app _ _ =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      match fn with
      | .const fnName _ =>
        if fnName == ` + "`OfNat.ofNat" + ` && args.size >= 2 then
          match args[1]!.consumeMData with
          | .lit (.natVal n) => k8JsonNatConst n
          | _ => k8JsonNode "other" ["\"name\":" ++ jsonEscape (toString fnName)]
        else if fnName == ` + "`Nat.succ" + ` && args.size == 1 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          k8JsonNode "add" ["\"args\":[" ++ a ++ "," ++ k8JsonNatConst 1 ++ "]"]
        else if fnName == ` + "`Nat.add" + ` && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "add" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`HAdd.hAdd" + ` && args.size == 6 then
          let a := k8EncodeExpr env fuel' ctx args[4]!
          let b := k8EncodeExpr env fuel' ctx args[5]!
          k8JsonNode "add" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`Eq" + ` && args.size == 3 then
          let a := k8EncodeExpr env fuel' ctx args[1]!
          let b := k8EncodeExpr env fuel' ctx args[2]!
          k8JsonNode "eq" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`Ne" + ` && args.size == 3 then
          let a := k8EncodeExpr env fuel' ctx args[1]!
          let b := k8EncodeExpr env fuel' ctx args[2]!
          let eqN := k8JsonNode "eq" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
          k8JsonNode "not" ["\"args\":[" ++ eqN ++ "]"]
        else if fnName == ` + "`BEq.beq" + ` && args.size == 4 then
          let a := k8EncodeExpr env fuel' ctx args[2]!
          let b := k8EncodeExpr env fuel' ctx args[3]!
          k8JsonNode "eq" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`Nat.beq" + ` && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "eq" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`decide" + ` && args.size == 2 then
          k8EncodeExpr env fuel' ctx args[0]!
        else if fnName == ` + "`LT.lt" + ` && args.size == 4 then
          let a := k8EncodeExpr env fuel' ctx args[2]!
          let b := k8EncodeExpr env fuel' ctx args[3]!
          k8JsonNode "lt" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if (fnName == ` + "`Nat.lt" + ` || fnName == ` + "`Nat.blt" + `) && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "lt" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`GT.gt" + ` && args.size == 4 then
          let a := k8EncodeExpr env fuel' ctx args[3]!
          let b := k8EncodeExpr env fuel' ctx args[2]!
          k8JsonNode "lt" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`LE.le" + ` && args.size == 4 then
          let a := k8EncodeExpr env fuel' ctx args[2]!
          let b := k8EncodeExpr env fuel' ctx args[3]!
          k8JsonNode "le" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if (fnName == ` + "`Nat.le" + ` || fnName == ` + "`Nat.ble" + `) && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "le" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`GE.ge" + ` && args.size == 4 then
          let a := k8EncodeExpr env fuel' ctx args[3]!
          let b := k8EncodeExpr env fuel' ctx args[2]!
          k8JsonNode "le" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if (fnName == ` + "`Not" + ` || fnName == ` + "`Bool.not" + `) && args.size == 1 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          k8JsonNode "not" ["\"args\":[" ++ a ++ "]"]
        else if (fnName == ` + "`And" + ` || fnName == ` + "`Bool.and" + ` || fnName == ` + "`and" + `) && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "and" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if (fnName == ` + "`Or" + ` || fnName == ` + "`Bool.or" + ` || fnName == ` + "`or" + `) && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "or" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`Iff" + ` && args.size == 2 then
          let a := k8EncodeExpr env fuel' ctx args[0]!
          let b := k8EncodeExpr env fuel' ctx args[1]!
          k8JsonNode "iff" ["\"args\":[" ++ a ++ "," ++ b ++ "]"]
        else if fnName == ` + "`Exists" + ` && args.size == 2 then
          match args[1]!.consumeMData with
          | .lam bn dom body _ =>
            let nm := k8FreshBinder bn ctx
            let bs := k8SortName dom
            let bJson := k8EncodeExpr env fuel' (nm :: ctx) body
            k8JsonNode "exists" ["\"binder\":" ++ jsonEscape nm, "\"binder_sort\":" ++ jsonEscape bs, "\"args\":[" ++ bJson ++ "]"]
          | _ =>
            let bs := k8SortName args[0]!
            k8JsonNode "exists" ["\"binder\":\"_\"", "\"binder_sort\":" ++ jsonEscape bs, "\"args\":[" ++ k8JsonNode "other" [] ++ "]"]
        else if fnName == ` + "`ite" + ` && args.size == 5 then
          let c := k8EncodeExpr env fuel' ctx args[1]!
          let t := k8EncodeExpr env fuel' ctx args[3]!
          let f := k8EncodeExpr env fuel' ctx args[4]!
          k8JsonNode "ite" ["\"args\":[" ++ c ++ "," ++ t ++ "," ++ f ++ "]"]
        else if fnName == ` + "`dite" + ` && args.size == 5 then
          let c := k8EncodeExpr env fuel' ctx args[1]!
          let tExpr := match args[3]!.consumeMData with | .lam _ _ b _ => b | x => x
          let fExpr := match args[4]!.consumeMData with | .lam _ _ b _ => b | x => x
          let t := k8EncodeExpr env fuel' ("_h" :: ctx) tExpr
          let f := k8EncodeExpr env fuel' ("_h" :: ctx) fExpr
          k8JsonNode "ite" ["\"args\":[" ++ c ++ "," ++ t ++ "," ++ f ++ "]"]
        else if fnName == ` + "`cond" + ` && args.size == 4 then
          let c := k8EncodeExpr env fuel' ctx args[1]!
          let t := k8EncodeExpr env fuel' ctx args[2]!
          let f := k8EncodeExpr env fuel' ctx args[3]!
          k8JsonNode "ite" ["\"args\":[" ++ c ++ "," ++ t ++ "," ++ f ++ "]"]
        else if args.size == 4 && (k8IsNatZeroMatcher env fnName).isSome then
          let mode := (k8IsNatZeroMatcher env fnName).getD "succ"
          let scrut := k8EncodeExpr env fuel' ctx args[1]!
          let zArm :=
            match args[2]!.consumeMData with
            | .lam _ (.const ` + "`Unit" + ` _) b _ => k8EncodeExpr env fuel' ("_u" :: ctx) b
            | raw => k8EncodeExpr env fuel' ctx raw
          let (sBinder, sArm) :=
            match args[3]!.consumeMData with
            | .lam bn _ b _ =>
              let nm := k8FreshBinder bn ctx
              (nm, k8EncodeExpr env fuel' (nm :: ctx) b)
            | raw => ("_k", k8EncodeExpr env fuel' ctx raw)
          k8JsonNode "nat_match" [
            "\"binder\":" ++ jsonEscape sBinder,
            "\"nat_match_mode\":" ++ jsonEscape mode,
            "\"args\":[" ++ scrut ++ "," ++ zArm ++ "," ++ sArm ++ "]"
          ]
        else if k8IsTrackedSpec env fnName then
          let encArgs := args.toList.map (fun a => k8EncodeExpr env fuel' ctx a)
          k8JsonNode "app" ["\"name\":" ++ jsonEscape (toString fnName), "\"args\":" ++ jsonList encArgs]
        else
          k8JsonNode "other" ["\"name\":" ++ jsonEscape (toString fnName)]
      | _ => k8JsonNode "other" []
    | _ => k8JsonNode "other" []

def k8FlipPol (p : String) : String :=
  if p == "pos" then "neg"
  else if p == "neg" then "pos"
  else "both"

def k8CollectPredUses (env : Environment) (fuel : Nat) (ctx : List String) (pol : String) (e : Expr) : List String :=
  match fuel with
  | 0 => []
  | fuel' + 1 =>
    let e := e.consumeMData
    match e with
    | .letE _ _ val body _ => k8CollectPredUses env fuel' ctx pol (body.instantiate1 val)
    | .forallE n dom body _ =>
      let bn := k8FreshBinder n ctx
      if k8IsPropExpr env 12 dom then
        k8CollectPredUses env fuel' ctx (k8FlipPol pol) dom ++
        k8CollectPredUses env fuel' (bn :: ctx) pol body
      else
        k8CollectPredUses env fuel' (bn :: ctx) pol body
    | .const n _ =>
      if k8IsTrackedSpec env n then
        ["{\"pred\":" ++ jsonEscape (toString n) ++ ",\"polarity\":" ++ jsonEscape pol ++ ",\"args\":[]}"]
      else []
    | .app _ _ =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      match fn with
      | .const fnName _ =>
        if fnName == ` + "`Not" + ` && args.size == 1 then
          k8CollectPredUses env fuel' ctx (k8FlipPol pol) args[0]!
        else if (fnName == ` + "`And" + ` || fnName == ` + "`Or" + `) && args.size == 2 then
          k8CollectPredUses env fuel' ctx pol args[0]! ++ k8CollectPredUses env fuel' ctx pol args[1]!
        else if fnName == ` + "`Iff" + ` && args.size == 2 then
          k8CollectPredUses env fuel' ctx "both" args[0]! ++ k8CollectPredUses env fuel' ctx "both" args[1]!
        else if fnName == ` + "`Exists" + ` && args.size == 2 then
          match args[1]!.consumeMData with
          | .lam bn _ body _ =>
            let nm := k8FreshBinder bn ctx
            k8CollectPredUses env fuel' (nm :: ctx) pol body
          | _ => []
        else if fnName == ` + "`Eq" + ` && args.size == 3 then
          match args[0]!.consumeMData with
          | .const ` + "`Bool" + ` _ =>
            match args[1]!.consumeMData, args[2]!.consumeMData with
            | lhs, .const ` + "`Bool.true" + ` _ => k8CollectPredUses env fuel' ctx pol lhs
            | .const ` + "`Bool.true" + ` _, rhs => k8CollectPredUses env fuel' ctx pol rhs
            | lhs, .const ` + "`Bool.false" + ` _ => k8CollectPredUses env fuel' ctx (k8FlipPol pol) lhs
            | .const ` + "`Bool.false" + ` _, rhs => k8CollectPredUses env fuel' ctx (k8FlipPol pol) rhs
            | lhs, rhs => k8CollectPredUses env fuel' ctx "both" lhs ++ k8CollectPredUses env fuel' ctx "both" rhs
          | .sort l =>
            if l.isZero then
              k8CollectPredUses env fuel' ctx "both" args[1]! ++ k8CollectPredUses env fuel' ctx "both" args[2]!
            else []
          | _ => []
        else if fnName == ` + "`ite" + ` && args.size == 5 then
          k8CollectPredUses env fuel' ctx "both" args[1]! ++
          k8CollectPredUses env fuel' ctx pol args[3]! ++
          k8CollectPredUses env fuel' ctx pol args[4]!
        else if k8IsTrackedSpec env fnName then
          let encArgs := args.toList.map (fun a => k8EncodeExpr env 12 ctx a)
          ["{\"pred\":" ++ jsonEscape (toString fnName) ++ ",\"polarity\":" ++ jsonEscape pol ++ ",\"args\":" ++ jsonList encArgs ++ "}"]
        else []
      | _ => []
    | _ => []

def k8PeelLambdas (fuel : Nat) (ctx : List String) (acc : List (String × String)) (e : Expr) :
    List (String × String) × List String × Expr :=
  match fuel with
  | 0 => (acc, ctx, e)
  | fuel' + 1 =>
    match e.consumeMData with
    | .lam n dom body _ =>
      let bn := k8FreshBinder n ctx
      let bs := k8SortName dom
      k8PeelLambdas fuel' (bn :: ctx) (acc ++ [(bn, bs)]) body
    | other => (acc, ctx, other)

def k8PeelTheorem (env : Environment) (fuel : Nat) (ctx : List String)
    (binders : List (String × String)) (hyps : List String) (e : Expr) :
    List (String × String) × List String × String :=
  match fuel with
  | 0 => (binders, hyps, k8EncodeExpr env 16 ctx e)
  | fuel' + 1 =>
    match e.consumeMData with
    | .forallE n dom body _ =>
      let bn := k8FreshBinder n ctx
      if k8IsPropExpr env 12 dom then
        let hJson := k8EncodeExpr env 16 ctx dom
        k8PeelTheorem env fuel' (bn :: ctx) binders (hyps ++ [hJson]) body
      else
        let bs := k8SortName dom
        k8PeelTheorem env fuel' (bn :: ctx) (binders ++ [(bn, bs)]) hyps body
    | other => (binders, hyps, k8EncodeExpr env 16 ctx other)

def k8JsonBinders (bs : List (String × String)) : String :=
  jsonList (bs.map fun (nm, st) => "{\"name\":" ++ jsonEscape nm ++ ",\"sort\":" ++ jsonEscape st ++ "}")

def k8ExtractSpecs (env : Environment) : List String :=
  env.constants.map₁.fold (init := []) fun acc (n : Name) (cinfo : ConstantInfo) =>
    if !k8IsTrackedSpec env n then
      acc
    else
      match cinfo with
      | .defnInfo di =>
        match k8ReturnSort 32 di.type with
        | some retSort =>
          let (binders, ctx, body) := k8PeelLambdas 24 [] [] di.value
          let bodyJson := k8EncodeExpr env 20 ctx body
          let modStr := moduleNameOf env n
          let row := "{" ++
            "\"name\":" ++ jsonEscape (toString n) ++ "," ++
            "\"module\":" ++ jsonEscape modStr ++ "," ++
            "\"ret_sort\":" ++ jsonEscape retSort ++ "," ++
            "\"binders\":" ++ k8JsonBinders binders ++ "," ++
            "\"body\":" ++ bodyJson ++
          "}"
          acc ++ [row]
        | none => acc
      | _ => acc

def k8ExtractTheorems (env : Environment) (targets : List String) : List String :=
  let names : List Name :=
    if !targets.isEmpty then
      targets.map String.toName
    else
      (env.constants.map₁.fold (init := []) fun acc (n : Name) (cinfo : ConstantInfo) =>
        match cinfo with
        | .thmInfo _ =>
          let modStr := moduleNameOf env n
          if isInitModule modStr || isVendorModule modStr || isBugInjectionModule modStr || k8IsAuxDeclName n then
            acc
          else
            acc ++ [n]
        | _ => acc).take 512
  names.foldl (init := []) fun acc n =>
    match env.find? n with
    | some (.thmInfo ti) =>
      let modStr := moduleNameOf env n
      if isInitModule modStr || isVendorModule modStr || isBugInjectionModule modStr then
        acc
      else
        let (binders, hyps, concl) := k8PeelTheorem env 48 [] [] [] ti.type
        let uses := k8CollectPredUses env 32 [] "pos" ti.type
        let row := "{" ++
          "\"name\":" ++ jsonEscape (toString n) ++ "," ++
          "\"module\":" ++ jsonEscape modStr ++ "," ++
          "\"binders\":" ++ k8JsonBinders binders ++ "," ++
          "\"hypotheses\":" ++ jsonList hyps ++ "," ++
          "\"conclusion\":" ++ concl ++ "," ++
          "\"pred_uses\":" ++ jsonList uses ++
        "}"
        acc ++ [row]
    | _ => acc
`

// normalizeZ3Mode validates and normalizes the `--z3` mode flag.
func normalizeZ3Mode(raw string) (string, error) {
	m := strings.ToLower(strings.TrimSpace(raw))
	if m == "" {
		return Z3ModeAuto, nil
	}
	switch m {
	case Z3ModeAuto, Z3ModeOff, Z3ModeRequire:
		return m, nil
	default:
		return "", fmt.Errorf("invalid --z3 mode %q (expected auto|off|require)", raw)
	}
}

// DetectZ3Binary locates `z3` on PATH when mode != off.
func DetectZ3Binary(z3Mode string) (string, bool) {
	if z3Mode == Z3ModeOff {
		return "", false
	}
	p, err := exec.LookPath("z3")
	if err != nil || strings.TrimSpace(p) == "" {
		return "", false
	}
	return p, true
}

// triBool represents a three-valued exact logical result: unknown (0), false (-1), true (+1).
type triBool int

const (
	triUnknown triBool = 0
	triFalse   triBool = -1
	triTrue    triBool = 1
)

func exprEqual(a, b *RefutoExpr) bool {
	if a == nil || b == nil {
		return false
	}
	// Opaque `other` nodes omit arguments and must NEVER compare structurally equal.
	if a.Kind == "other" || b.Kind == "other" {
		return false
	}
	if a.Kind != b.Kind || a.Name != b.Name || a.Binder != b.Binder || a.NatMatchMode != b.NatMatchMode {
		return false
	}
	if a.NatVal.isValid() != b.NatVal.isValid() {
		return false
	}
	if a.NatVal.isValid() && a.NatVal.Int.Cmp(b.NatVal.Int) != 0 {
		return false
	}
	if (a.BoolVal == nil) != (b.BoolVal == nil) {
		return false
	}
	if a.BoolVal != nil && *a.BoolVal != *b.BoolVal {
		return false
	}
	if len(a.Args) != len(b.Args) {
		return false
	}
	for i := range a.Args {
		if !exprEqual(a.Args[i], b.Args[i]) {
			return false
		}
	}
	return true
}

func isNatZero(e *RefutoExpr) bool {
	return e != nil && e.Kind == "const" && e.NatVal.isZero()
}

func natConstVal(e *RefutoExpr) (*big.Int, bool) {
	if e == nil {
		return nil, false
	}
	if e.Kind == "const" && e.NatVal.isValid() {
		return new(big.Int).Set(e.NatVal.Int), true
	}
	if e.Kind == "add" && len(e.Args) == 2 {
		a, okA := natConstVal(e.Args[0])
		b, okB := natConstVal(e.Args[1])
		if okA && okB {
			return new(big.Int).Add(a, b), true
		}
	}
	return nil, false
}

// isStrictlyPositiveNatExpr reports whether e is provably >= 1 for all Nat assignments.
func isStrictlyPositiveNatExpr(e *RefutoExpr) bool {
	if e == nil {
		return false
	}
	if v, ok := natConstVal(e); ok {
		return v.Cmp(bigOne) >= 0
	}
	if e.Kind == "add" && len(e.Args) == 2 {
		return isStrictlyPositiveNatExpr(e.Args[0]) || isStrictlyPositiveNatExpr(e.Args[1])
	}
	return false
}

// evalStructural performs sound, zero-false-positive structural truth checking
// over Lean 4 Nat/Bool/Prop Expr ASTs.
func evalStructural(e *RefutoExpr, varSorts map[string]string) triBool {
	if e == nil {
		return triUnknown
	}
	switch e.Kind {
	case "top":
		return triTrue
	case "bot":
		return triFalse
	case "bool_lit":
		if e.BoolVal != nil {
			if *e.BoolVal {
				return triTrue
			}
			return triFalse
		}
		return triUnknown
	case "not":
		if len(e.Args) == 1 {
			v := evalStructural(e.Args[0], varSorts)
			if v == triTrue {
				return triFalse
			}
			if v == triFalse {
				return triTrue
			}
		}
		return triUnknown
	case "eq":
		if len(e.Args) == 2 {
			if exprEqual(e.Args[0], e.Args[1]) {
				return triTrue
			}
			la, okA := natConstVal(e.Args[0])
			rb, okB := natConstVal(e.Args[1])
			if okA && okB {
				if la.Cmp(rb) == 0 {
					return triTrue
				}
				return triFalse
			}
			if (isNatZero(e.Args[0]) && isStrictlyPositiveNatExpr(e.Args[1])) ||
				(isNatZero(e.Args[1]) && isStrictlyPositiveNatExpr(e.Args[0])) {
				return triFalse
			}
		}
		return triUnknown
	case "lt":
		if len(e.Args) == 2 {
			if exprEqual(e.Args[0], e.Args[1]) {
				return triFalse
			}
			if isNatZero(e.Args[1]) {
				// Over Nat, x < 0 is always False.
				return triFalse
			}
			la, okA := natConstVal(e.Args[0])
			rb, okB := natConstVal(e.Args[1])
			if okA && okB {
				if la.Cmp(rb) < 0 {
					return triTrue
				}
				return triFalse
			}
		}
		return triUnknown
	case "le":
		if len(e.Args) == 2 {
			if exprEqual(e.Args[0], e.Args[1]) {
				return triTrue
			}
			if isNatZero(e.Args[0]) {
				// Over Nat, 0 <= x is always True.
				return triTrue
			}
			la, okA := natConstVal(e.Args[0])
			rb, okB := natConstVal(e.Args[1])
			if okA && okB {
				if la.Cmp(rb) <= 0 {
					return triTrue
				}
				return triFalse
			}
		}
		return triUnknown
	case "or":
		if len(e.Args) == 2 {
			a := evalStructural(e.Args[0], varSorts)
			b := evalStructural(e.Args[1], varSorts)
			if a == triTrue || b == triTrue {
				return triTrue
			}
			if a == triFalse && b == triFalse {
				return triFalse
			}
			// Excluded middle `P ∨ ¬P` or `¬P ∨ P`.
			if e.Args[1].Kind == "not" && len(e.Args[1].Args) == 1 && exprEqual(e.Args[0], e.Args[1].Args[0]) {
				return triTrue
			}
			if e.Args[0].Kind == "not" && len(e.Args[0].Args) == 1 && exprEqual(e.Args[1], e.Args[0].Args[0]) {
				return triTrue
			}
			// Bool exhaustiveness `b = true ∨ b = false`.
			if isBoolExhaustiveOr(e.Args[0], e.Args[1], varSorts) {
				return triTrue
			}
		}
		return triUnknown
	case "and":
		if len(e.Args) == 2 {
			a := evalStructural(e.Args[0], varSorts)
			b := evalStructural(e.Args[1], varSorts)
			if a == triFalse || b == triFalse {
				return triFalse
			}
			if a == triTrue && b == triTrue {
				return triTrue
			}
			if isDirectContradictionPair(e.Args[0], e.Args[1]) {
				return triFalse
			}
		}
		return triUnknown
	case "imp":
		if len(e.Args) == 2 {
			a := evalStructural(e.Args[0], varSorts)
			b := evalStructural(e.Args[1], varSorts)
			if a == triFalse || b == triTrue {
				return triTrue
			}
			if a == triTrue && b == triFalse {
				return triFalse
			}
			if exprEqual(e.Args[0], e.Args[1]) {
				return triTrue
			}
		}
		return triUnknown
	case "iff":
		if len(e.Args) == 2 {
			if exprEqual(e.Args[0], e.Args[1]) {
				return triTrue
			}
			a := evalStructural(e.Args[0], varSorts)
			b := evalStructural(e.Args[1], varSorts)
			if a != triUnknown && b != triUnknown {
				if a == b {
					return triTrue
				}
				return triFalse
			}
		}
		return triUnknown
	case "ite":
		if len(e.Args) == 3 {
			c := evalStructural(e.Args[0], varSorts)
			t := evalStructural(e.Args[1], varSorts)
			f := evalStructural(e.Args[2], varSorts)
			if c == triTrue {
				return t
			}
			if c == triFalse {
				return f
			}
			if t == triTrue && f == triTrue {
				return triTrue
			}
			if t == triFalse && f == triFalse {
				return triFalse
			}
		}
		return triUnknown
	case "nat_match":
		if len(e.Args) == 3 {
			z := evalStructural(e.Args[1], varSorts)
			s := evalStructural(e.Args[2], varSorts)
			if z == triTrue && s == triTrue {
				return triTrue
			}
			if z == triFalse && s == triFalse {
				return triFalse
			}
		}
		return triUnknown
	}
	return triUnknown
}

func isBoolEqLit(e *RefutoExpr, varSorts map[string]string) (string, bool, bool) {
	if e == nil || e.Kind != "eq" || len(e.Args) != 2 {
		return "", false, false
	}
	if e.Args[0].Kind == "var" && e.Args[1].Kind == "bool_lit" && e.Args[1].BoolVal != nil {
		if varSorts[e.Args[0].Name] == "Bool" {
			return e.Args[0].Name, *e.Args[1].BoolVal, true
		}
	}
	if e.Args[1].Kind == "var" && e.Args[0].Kind == "bool_lit" && e.Args[0].BoolVal != nil {
		if varSorts[e.Args[1].Name] == "Bool" {
			return e.Args[1].Name, *e.Args[0].BoolVal, true
		}
	}
	return "", false, false
}

func isBoolExhaustiveOr(a, b *RefutoExpr, varSorts map[string]string) bool {
	na, va, okA := isBoolEqLit(a, varSorts)
	nb, vb, okB := isBoolEqLit(b, varSorts)
	return okA && okB && na == nb && va != vb
}

func isDirectContradictionPair(a, b *RefutoExpr) bool {
	if a == nil || b == nil {
		return false
	}
	// P ∧ ¬P or ¬P ∧ P
	if b.Kind == "not" && len(b.Args) == 1 && exprEqual(a, b.Args[0]) {
		return true
	}
	if a.Kind == "not" && len(a.Args) == 1 && exprEqual(b, a.Args[0]) {
		return true
	}
	// x = 0 ∧ 0 < x (or symmetric)
	if isEqVarZero(a) != "" && isPosGuardOnVar(b, isEqVarZero(a)) {
		return true
	}
	if isEqVarZero(b) != "" && isPosGuardOnVar(a, isEqVarZero(b)) {
		return true
	}
	// x < y ∧ y ≤ x  or  x < y ∧ y < x
	if a.Kind == "lt" && len(a.Args) == 2 && (b.Kind == "le" || b.Kind == "lt") && len(b.Args) == 2 {
		if exprEqual(a.Args[0], b.Args[1]) && exprEqual(a.Args[1], b.Args[0]) {
			return true
		}
	}
	if b.Kind == "lt" && len(b.Args) == 2 && (a.Kind == "le" || a.Kind == "lt") && len(a.Args) == 2 {
		if exprEqual(b.Args[0], a.Args[1]) && exprEqual(b.Args[1], a.Args[0]) {
			return true
		}
	}
	return false
}

func isEqVarZero(e *RefutoExpr) string {
	if e == nil || e.Kind != "eq" || len(e.Args) != 2 {
		return ""
	}
	if e.Args[0].Kind == "var" && isNatZero(e.Args[1]) {
		return e.Args[0].Name
	}
	if e.Args[1].Kind == "var" && isNatZero(e.Args[0]) {
		return e.Args[1].Name
	}
	return ""
}

// isPosGuardOnVar reports whether e enforces `v >= 1` (e.g. `1 <= v`, `0 < v`, `v != 0`).
func isPosGuardOnVar(e *RefutoExpr, varName string) bool {
	if e == nil || varName == "" {
		return false
	}
	switch e.Kind {
	case "and":
		if len(e.Args) == 2 {
			return isPosGuardOnVar(e.Args[0], varName) || isPosGuardOnVar(e.Args[1], varName)
		}
	case "le":
		if len(e.Args) == 2 && e.Args[1].Kind == "var" && e.Args[1].Name == varName {
			if c, ok := natConstVal(e.Args[0]); ok && c.Cmp(bigOne) >= 0 {
				return true
			}
		}
	case "lt":
		if len(e.Args) == 2 && e.Args[1].Kind == "var" && e.Args[1].Name == varName {
			if c, ok := natConstVal(e.Args[0]); ok && c.Sign() >= 0 {
				return true
			}
		}
	case "not":
		if len(e.Args) == 1 && isEqVarZero(e.Args[0]) == varName {
			return true
		}
	case "eq":
		if len(e.Args) == 2 {
			if e.Args[0].Kind == "var" && e.Args[0].Name == varName && isStrictlyPositiveNatExpr(e.Args[1]) {
				return true
			}
			if e.Args[1].Kind == "var" && e.Args[1].Name == varName && isStrictlyPositiveNatExpr(e.Args[0]) {
				return true
			}
		}
	}
	return false
}

// collectExprProps walks an expression to check purity (only pure Nat/Bool
// arithmetic/logic without opaque/quantifier nodes), whether `+` is used, and
// collects all arbitrary-precision integer constants for sound adaptive domain sizing.
func collectExprProps(e *RefutoExpr) (pureQF bool, hasAdd bool, maxConst *big.Int, consts []*big.Int) {
	pureQF = true
	maxConst = new(big.Int)
	var walk func(n *RefutoExpr)
	walk = func(n *RefutoExpr) {
		if n == nil {
			pureQF = false
			return
		}
		switch n.Kind {
		case "top", "bot", "bool_lit", "var":
			return
		case "const":
			if n.NatVal.isValid() {
				v := new(big.Int).Set(n.NatVal.Int)
				if v.Cmp(maxConst) > 0 {
					maxConst.Set(v)
				}
				consts = append(consts, v)
			} else {
				pureQF = false
			}
		case "add":
			hasAdd = true
			for _, a := range n.Args {
				walk(a)
			}
		case "eq", "lt", "le", "not", "and", "or", "imp", "iff", "ite", "nat_match":
			for _, a := range n.Args {
				walk(a)
			}
		default:
			// forall, exists, app, other
			pureQF = false
		}
	}
	walk(e)
	return pureQF, hasAdd, maxConst, consts
}

func evalFiniteVal(e *RefutoExpr, natEnv map[string]*big.Int, boolEnv map[string]bool) (val *big.Int, isBool bool, bVal bool, ok bool) {
	if e == nil {
		return nil, false, false, false
	}
	switch e.Kind {
	case "top":
		return nil, true, true, true
	case "bot":
		return nil, true, false, true
	case "bool_lit":
		if e.BoolVal == nil {
			return nil, false, false, false
		}
		return nil, true, *e.BoolVal, true
	case "const":
		if !e.NatVal.isValid() {
			return nil, false, false, false
		}
		return new(big.Int).Set(e.NatVal.Int), false, false, true
	case "var":
		if v, exists := natEnv[e.Name]; exists && v != nil {
			return new(big.Int).Set(v), false, false, true
		}
		if bv, exists := boolEnv[e.Name]; exists {
			return nil, true, bv, true
		}
		return nil, false, false, false
	case "add":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		a, ab, _, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		b, bb, _, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || ab || bb {
			return nil, false, false, false
		}
		return new(big.Int).Add(a, b), false, false, true
	case "eq":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		a, ab, av, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		b, bb, bv, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || ab != bb {
			return nil, false, false, false
		}
		if ab {
			return nil, true, av == bv, true
		}
		return nil, true, a.Cmp(b) == 0, true
	case "lt":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		a, ab, _, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		b, bb, _, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || ab || bb {
			return nil, false, false, false
		}
		return nil, true, a.Cmp(b) < 0, true
	case "le":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		a, ab, _, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		b, bb, _, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || ab || bb {
			return nil, false, false, false
		}
		return nil, true, a.Cmp(b) <= 0, true
	case "not":
		if len(e.Args) != 1 {
			return nil, false, false, false
		}
		_, ab, av, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		if !okA || !ab {
			return nil, false, false, false
		}
		return nil, true, !av, true
	case "and":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		_, ab, av, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		_, bb, bv, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || !ab || !bb {
			return nil, false, false, false
		}
		return nil, true, av && bv, true
	case "or":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		_, ab, av, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		_, bb, bv, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || !ab || !bb {
			return nil, false, false, false
		}
		return nil, true, av || bv, true
	case "imp":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		_, ab, av, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		_, bb, bv, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || !ab || !bb {
			return nil, false, false, false
		}
		return nil, true, (!av) || bv, true
	case "iff":
		if len(e.Args) != 2 {
			return nil, false, false, false
		}
		_, ab, av, okA := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		_, bb, bv, okB := evalFiniteVal(e.Args[1], natEnv, boolEnv)
		if !okA || !okB || !ab || !bb {
			return nil, false, false, false
		}
		return nil, true, av == bv, true
	case "ite":
		if len(e.Args) != 3 {
			return nil, false, false, false
		}
		_, cb, cv, okC := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		if !okC || !cb {
			return nil, false, false, false
		}
		if cv {
			return evalFiniteVal(e.Args[1], natEnv, boolEnv)
		}
		return evalFiniteVal(e.Args[2], natEnv, boolEnv)
	case "nat_match":
		if len(e.Args) != 3 {
			return nil, false, false, false
		}
		sv, sb, _, okS := evalFiniteVal(e.Args[0], natEnv, boolEnv)
		if !okS || sb {
			return nil, false, false, false
		}
		if sv.Sign() == 0 {
			return evalFiniteVal(e.Args[1], natEnv, boolEnv)
		}
		boundVal := new(big.Int).Sub(sv, bigOne)
		if e.NatMatchMode == "wild" {
			boundVal = new(big.Int).Set(sv)
		}
		oldVal, hadOld := natEnv[e.Binder]
		natEnv[e.Binder] = boundVal
		v, isB, bv, okR := evalFiniteVal(e.Args[2], natEnv, boolEnv)
		if hadOld {
			natEnv[e.Binder] = oldVal
		} else {
			delete(natEnv, e.Binder)
		}
		return v, isB, bv, okR
	default:
		return nil, false, false, false
	}
}

type finiteEvalResult struct {
	sawTrue     bool
	sawFalse    bool
	allDecided  bool
	complete    bool // true iff finite domain is mathematically complete for all Nat/Bool
	trueWitness string
	falseWit    string
}

func probeFiniteDomain(binders []k8BinderPayload, body *RefutoExpr) finiteEvalResult {
	res := finiteEvalResult{allDecided: true}
	if len(binders) == 0 {
		_, isB, bv, ok := evalFiniteVal(body, map[string]*big.Int{}, map[string]bool{})
		if !ok || !isB {
			return finiteEvalResult{allDecided: false}
		}
		res.complete = true
		if bv {
			res.sawTrue = true
			res.trueWitness = "{}"
		} else {
			res.sawFalse = true
			res.falseWit = "{}"
		}
		return res
	}
	if len(binders) > 3 {
		return finiteEvalResult{allDecided: false}
	}
	for _, b := range binders {
		if b.Sort != "Nat" && b.Sort != "Bool" {
			return finiteEvalResult{allDecided: false}
		}
	}
	pureQF, hasAdd, maxConst, consts := collectExprProps(body)
	if !pureQF {
		return finiteEvalResult{allDecided: false}
	}
	// Safe finite-domain ceiling: when constants exceed 256 (e.g., 2^64 / 2^255-19),
	// skip brute-force finite enumeration cleanly and rely on exact Z3 QF_LIA.
	if maxConst.Cmp(bigFiniteMaxConst) > 0 {
		return finiteEvalResult{allDecided: false}
	}

	// Build adaptive Nat probe domain containing {0,1,2,3} plus AST literal boundaries.
	natDomainSet := map[int64]bool{0: true, 1: true, 2: true, 3: true}
	for _, c := range consts {
		if c.Sign() >= 0 && c.Cmp(bigFiniteMaxConst) <= 0 {
			ci := c.Int64()
			if ci > 0 {
				natDomainSet[ci-1] = true
			}
			natDomainSet[ci] = true
			natDomainSet[ci+1] = true
		}
	}
	natDom := make([]int64, 0, len(natDomainSet))
	for v := range natDomainSet {
		natDom = append(natDom, v)
	}
	slices.Sort(natDom)
	maxConstI64 := maxConst.Int64()
	if len(natDom) > 10 {
		// Keep {0,1,2,3} and the upper boundary around maxConst to bound Cartesian product.
		natDom = []int64{0, 1, 2, 3}
		if maxConstI64 > 3 {
			if maxConstI64-1 > 3 {
				natDom = append(natDom, maxConstI64-1)
			}
			natDom = append(natDom, maxConstI64, maxConstI64+1)
		}
	}

	// Order-type completeness theorem for quantifier-free (Nat, <, =, consts) without `+`:
	// if maxConst <= 2 and !hasAdd and natDom contains 0..maxConst+len(binders),
	// every possible Nat^k order type is represented in natDom.
	if !hasAdd && maxConst.Cmp(bigTwo) <= 0 {
		needed := maxConstI64 + int64(len(binders))
		allCovered := true
		for v := int64(0); v <= needed; v++ {
			if !slices.Contains(natDom, v) {
				allCovered = false
				break
			}
		}
		res.complete = allCovered
	}

	natEnv := make(map[string]*big.Int, len(binders))
	boolEnv := make(map[string]bool, len(binders))
	formatEnv := func() string {
		parts := make([]string, 0, len(binders))
		for _, b := range binders {
			if b.Sort == "Bool" {
				parts = append(parts, fmt.Sprintf("%s=%t", b.Name, boolEnv[b.Name]))
			} else {
				parts = append(parts, fmt.Sprintf("%s=%s", b.Name, natEnv[b.Name].String()))
			}
		}
		return strings.Join(parts, ", ")
	}

	var walk func(idx int)
	walk = func(idx int) {
		if !res.allDecided {
			return
		}
		if idx == len(binders) {
			_, isB, bv, ok := evalFiniteVal(body, natEnv, boolEnv)
			if !ok || !isB {
				res.allDecided = false
				return
			}
			if bv {
				if !res.sawTrue {
					res.sawTrue = true
					res.trueWitness = formatEnv()
				}
			} else {
				if !res.sawFalse {
					res.sawFalse = true
					res.falseWit = formatEnv()
				}
			}
			return
		}
		b := binders[idx]
		if b.Sort == "Bool" {
			for _, bv := range []bool{false, true} {
				boolEnv[b.Name] = bv
				walk(idx + 1)
			}
			delete(boolEnv, b.Name)
		} else {
			for _, nv := range natDom {
				natEnv[b.Name] = big.NewInt(nv)
				walk(idx + 1)
			}
			delete(natEnv, b.Name)
		}
	}
	walk(0)
	return res
}

type padoaGuardInfo struct {
	paramIdx int
	paramNm  string
	succArm  *RefutoExpr
	mode     string // nat_match_succ | nat_match_wild | ite_eq_zero
}

// detectGuardedZeroOverride identifies compiled-.olean guarded zero-overrides:
// `match r with | 0 => True | _ + 1 => succArm` or `if r = 0 then True else elseArm`.
func detectGuardedZeroOverride(spec k8SpecPayload) *padoaGuardInfo {
	if spec.Body == nil || len(spec.Binders) == 0 {
		return nil
	}
	findParamIdx := func(nm string) int {
		for i, b := range spec.Binders {
			if b.Name == nm && b.Sort == "Nat" {
				return i
			}
		}
		return -1
	}
	varSorts := make(map[string]string, len(spec.Binders))
	for _, b := range spec.Binders {
		varSorts[b.Name] = b.Sort
	}

	b := spec.Body
	if b.Kind == "nat_match" && len(b.Args) == 3 && b.Args[0].Kind == "var" {
		pIdx := findParamIdx(b.Args[0].Name)
		if pIdx >= 0 && evalStructural(b.Args[1], varSorts) == triTrue && evalStructural(b.Args[2], varSorts) != triTrue {
			mode := "nat_match_succ"
			if b.NatMatchMode == "wild" {
				mode = "nat_match_wild"
			}
			return &padoaGuardInfo{
				paramIdx: pIdx,
				paramNm:  b.Args[0].Name,
				succArm:  b.Args[2],
				mode:     mode,
			}
		}
	}
	if b.Kind == "ite" && len(b.Args) == 3 {
		if v := isEqVarZero(b.Args[0]); v != "" {
			pIdx := findParamIdx(v)
			if pIdx >= 0 && evalStructural(b.Args[1], varSorts) == triTrue && evalStructural(b.Args[2], varSorts) != triTrue {
				return &padoaGuardInfo{
					paramIdx: pIdx,
					paramNm:  v,
					succArm:  b.Args[2],
					mode:     "ite_eq_zero",
				}
			}
		}
	}
	return nil
}

// substituteExpr replaces bound variable names according to substMap (used to unfold
// tracked pure-QF_LIA spec predicates inside theorem hypotheses).
func substituteExpr(e *RefutoExpr, subst map[string]*RefutoExpr) *RefutoExpr {
	if e == nil {
		return nil
	}
	if e.Kind == "var" {
		if repl, ok := subst[e.Name]; ok {
			return repl
		}
		return e
	}
	cp := *e
	if len(e.Args) > 0 {
		cp.Args = make([]*RefutoExpr, len(e.Args))
		nextSubst := subst
		if e.Binder != "" {
			if _, shadowed := subst[e.Binder]; shadowed {
				nextSubst = make(map[string]*RefutoExpr, len(subst)-1)
				for k, v := range subst {
					if k != e.Binder {
						nextSubst[k] = v
					}
				}
			}
		}
		for i, a := range e.Args {
			cp.Args[i] = substituteExpr(a, nextSubst)
		}
	}
	return &cp
}

func unfoldTrackedApps(e *RefutoExpr, specMap map[string]k8SpecPayload, depth int) *RefutoExpr {
	if e == nil || depth <= 0 {
		return e
	}
	if e.Kind == "app" {
		if sp, ok := specMap[e.Name]; ok && sp.Body != nil && len(e.Args) == len(sp.Binders) {
			subst := make(map[string]*RefutoExpr, len(sp.Binders))
			for i, b := range sp.Binders {
				subst[b.Name] = unfoldTrackedApps(e.Args[i], specMap, depth-1)
			}
			return unfoldTrackedApps(substituteExpr(sp.Body, subst), specMap, depth-1)
		}
	}
	cp := *e
	if len(e.Args) > 0 {
		cp.Args = make([]*RefutoExpr, len(e.Args))
		for i, a := range e.Args {
			cp.Args[i] = unfoldTrackedApps(a, specMap, depth-1)
		}
	}
	return &cp
}

func smtIdent(raw string) string {
	var b strings.Builder
	b.WriteString("v_")
	for i := 0; i < len(raw); i++ {
		c := raw[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' {
			b.WriteByte(c)
		} else {
			b.WriteByte('_')
		}
	}
	return b.String()
}

type smtSort int

const (
	smtSortUnknown smtSort = iota
	smtSortInt
	smtSortBool
)

func exprToSMTLIB2(e *RefutoExpr, varSorts map[string]smtSort) (string, smtSort, bool) {
	if e == nil {
		return "", smtSortUnknown, false
	}
	switch e.Kind {
	case "top":
		return "true", smtSortBool, true
	case "bot":
		return "false", smtSortBool, true
	case "bool_lit":
		if e.BoolVal == nil {
			return "", smtSortUnknown, false
		}
		if *e.BoolVal {
			return "true", smtSortBool, true
		}
		return "false", smtSortBool, true
	case "const":
		if !e.NatVal.isValid() {
			return "", smtSortUnknown, false
		}
		return e.NatVal.String(), smtSortInt, true
	case "var":
		st, ok := varSorts[e.Name]
		if !ok || st == smtSortUnknown {
			return "", smtSortUnknown, false
		}
		return smtIdent(e.Name), st, true
	case "add":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortInt || sb != smtSortInt {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(+ %s %s)", a, b), smtSortInt, true
	case "eq":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != sb || sa == smtSortUnknown {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(= %s %s)", a, b), smtSortBool, true
	case "lt":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortInt || sb != smtSortInt {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(< %s %s)", a, b), smtSortBool, true
	case "le":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortInt || sb != smtSortInt {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(<= %s %s)", a, b), smtSortBool, true
	case "not":
		if len(e.Args) != 1 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		if !okA || sa != smtSortBool {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(not %s)", a), smtSortBool, true
	case "and":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortBool || sb != smtSortBool {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(and %s %s)", a, b), smtSortBool, true
	case "or":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortBool || sb != smtSortBool {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(or %s %s)", a, b), smtSortBool, true
	case "imp":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortBool || sb != smtSortBool {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(=> %s %s)", a, b), smtSortBool, true
	case "iff":
		if len(e.Args) != 2 {
			return "", smtSortUnknown, false
		}
		a, sa, okA := exprToSMTLIB2(e.Args[0], varSorts)
		b, sb, okB := exprToSMTLIB2(e.Args[1], varSorts)
		if !okA || !okB || sa != smtSortBool || sb != smtSortBool {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(= %s %s)", a, b), smtSortBool, true
	case "ite":
		if len(e.Args) != 3 {
			return "", smtSortUnknown, false
		}
		c, sc, okC := exprToSMTLIB2(e.Args[0], varSorts)
		t, st, okT := exprToSMTLIB2(e.Args[1], varSorts)
		f, sf, okF := exprToSMTLIB2(e.Args[2], varSorts)
		if !okC || !okT || !okF || sc != smtSortBool || st != sf || st == smtSortUnknown {
			return "", smtSortUnknown, false
		}
		return fmt.Sprintf("(ite %s %s %s)", c, t, f), st, true
	case "nat_match":
		if len(e.Args) != 3 {
			return "", smtSortUnknown, false
		}
		sc, ssc, okSc := exprToSMTLIB2(e.Args[0], varSorts)
		if !okSc || ssc != smtSortInt {
			return "", smtSortUnknown, false
		}
		z, sz, okZ := exprToSMTLIB2(e.Args[1], varSorts)
		if !okZ {
			return "", smtSortUnknown, false
		}
		nextSorts := make(map[string]smtSort, len(varSorts)+1)
		for k, v := range varSorts {
			nextSorts[k] = v
		}
		nextSorts[e.Binder] = smtSortInt
		s, ss, okS := exprToSMTLIB2(e.Args[2], nextSorts)
		if !okS || sz != ss || sz == smtSortUnknown {
			return "", smtSortUnknown, false
		}
		bindExpr := fmt.Sprintf("(- %s 1)", sc)
		if e.NatMatchMode == "wild" {
			bindExpr = sc
		}
		return fmt.Sprintf("(ite (= %s 0) %s (let ((%s %s)) %s))", sc, z, smtIdent(e.Binder), bindExpr, s), sz, true
	default:
		return "", smtSortUnknown, false
	}
}

type z3BatchQuery struct {
	id         string
	decls      []k8BinderPayload
	assertions []string
}

// runZ3Batch executes a batch of QF_LIA check-sat queries in a single `z3 -in -smt2`
// subprocess call and returns a map of query ID -> "sat" | "unsat".
func runZ3Batch(ctx context.Context, z3Path string, queries []z3BatchQuery) (map[string]string, int, error) {
	if z3Path == "" || len(queries) == 0 {
		return nil, 0, nil
	}
	var sb strings.Builder
	sb.WriteString("(set-logic QF_LIA)\n")
	for _, q := range queries {
		sb.WriteString("(push 1)\n")
		seen := make(map[string]bool, len(q.decls))
		for _, b := range q.decls {
			if seen[b.Name] {
				continue
			}
			seen[b.Name] = true
			id := smtIdent(b.Name)
			switch b.Sort {
			case "Nat":
				sb.WriteString(fmt.Sprintf("(declare-const %s Int)\n(assert (>= %s 0))\n", id, id))
			case "Bool":
				sb.WriteString(fmt.Sprintf("(declare-const %s Bool)\n", id))
			}
		}
		for _, asrt := range q.assertions {
			sb.WriteString(fmt.Sprintf("(assert %s)\n", asrt))
		}
		sb.WriteString(fmt.Sprintf("(echo \"__Q__%s\")\n(check-sat)\n(pop 1)\n", q.id))
	}
	sb.WriteString("(exit)\n")

	cctx, cancel := context.WithTimeout(ctx, 20*time.Second)
	defer cancel()
	cmd := exec.CommandContext(cctx, z3Path, "-in", "-smt2")
	cmd.Stdin = strings.NewReader(sb.String())
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	if err != nil && stdout.Len() == 0 {
		return nil, 0, fmt.Errorf("z3 execution failed: %w (%s)", err, clipSnippet(stderr.String(), 200))
	}

	results := make(map[string]string, len(queries))
	lines := strings.Split(strings.ReplaceAll(stdout.String(), "\r\n", "\n"), "\n")
	curID := ""
	completed := 0
	for _, raw := range lines {
		ln := strings.TrimSpace(raw)
		if ln == "" {
			continue
		}
		unq := strings.Trim(ln, "\"")
		if strings.HasPrefix(unq, "__Q__") {
			curID = strings.TrimPrefix(unq, "__Q__")
			continue
		}
		if curID != "" && (ln == "sat" || ln == "unsat" || ln == "unknown") {
			results[curID] = ln
			completed++
			curID = ""
		}
	}
	return results, completed, nil
}

func smtVarSortsForBinders(binders []k8BinderPayload) map[string]smtSort {
	m := make(map[string]smtSort, len(binders))
	for _, b := range binders {
		switch b.Sort {
		case "Nat":
			m[b.Name] = smtSortInt
		case "Bool":
			m[b.Name] = smtSortBool
		}
	}
	return m
}

func isDisproofConclusion(e *RefutoExpr) bool {
	if e == nil {
		return false
	}
	return e.Kind == "bot" || e.Kind == "not"
}

// evaluateKernel8Refuto runs the pure-Go compiled-.olean Expr Refuto evaluator
// plus optional Z3 QF_LIA SMT-LIB2 escalation and populates rep.Kernel8Refuto.
func evaluateKernel8Refuto(
	ctx context.Context,
	z3Mode string,
	specs []k8SpecPayload,
	theorems []k8TheoremPayload,
	phase1Passed bool,
	phase2Scanned bool,
	rep *AuditReport,
) {
	k8 := &Kernel8Report{
		SchemaVersion: Kernel8SchemaVersion,
		Status:        "INCONCLUSIVE",
		Z3Mode:        z3Mode,
	}

	z3Path, z3Found := DetectZ3Binary(z3Mode)
	if z3Found {
		k8.Z3Path = z3Path
	}
	if z3Mode == Z3ModeRequire && !z3Found {
		rep.Kernel8Refuto = k8
		rep.Violations = append(rep.Violations, "kernel8 refuto: --z3=require specified but z3 binary was not found on PATH")
		return
	}

	if !phase1Passed {
		k8.Status = "INCONCLUSIVE"
		rep.Kernel8Refuto = k8
		return
	}
	if !phase2Scanned {
		k8.Status = "INCONCLUSIVE"
		rep.Kernel8Refuto = k8
		return
	}

	// Deterministic ordering across specs and theorems.
	slices.SortFunc(specs, func(a, b k8SpecPayload) int { return strings.Compare(a.Name, b.Name) })
	slices.SortFunc(theorems, func(a, b k8TheoremPayload) int { return strings.Compare(a.Name, b.Name) })

	k8.SpecsScanned = len(specs)
	k8.TheoremsScanned = len(theorems)

	specMap := make(map[string]k8SpecPayload, len(specs))
	for _, sp := range specs {
		specMap[sp.Name] = sp
	}

	// Aggregate polarity occurrences and Padoa boundary-guard coverage per spec predicate.
	type predUsageStats struct {
		posCount int
		negCount int
		bothCnt  int
		// Padoa guard tracking: for each occurrence in a headline theorem, record
		// whether the matched parameter argument is guarded >= 1.
		totalUses       int
		guardedUses     int
		unguardedUses   int
		guardingThms    []string
		padoaGuardParam int
	}
	usage := make(map[string]*predUsageStats, len(specs))
	padoaInfo := make(map[string]*padoaGuardInfo)
	for _, sp := range specs {
		pi := detectGuardedZeroOverride(sp)
		if pi != nil {
			padoaInfo[sp.Name] = pi
		}
		st := &predUsageStats{padoaGuardParam: -1}
		if pi != nil {
			st.padoaGuardParam = pi.paramIdx
		}
		usage[sp.Name] = st
	}

	for _, thm := range theorems {
		// Precompute which theorem variables are guarded >= 1 in theorem hypotheses.
		guardedVars := make(map[string]bool)
		for _, b := range thm.Binders {
			if b.Sort == "Nat" {
				for _, h := range thm.Hypotheses {
					if isPosGuardOnVar(h, b.Name) {
						guardedVars[b.Name] = true
						break
					}
				}
			}
		}
		for _, u := range thm.PredUses {
			st, ok := usage[u.Pred]
			if !ok {
				continue
			}
			switch u.Polarity {
			case "pos":
				st.posCount++
			case "neg":
				st.negCount++
			default:
				st.bothCnt++
			}
			st.totalUses++
			if st.padoaGuardParam >= 0 && st.padoaGuardParam < len(u.Args) {
				arg := u.Args[st.padoaGuardParam]
				isGuarded := false
				if arg != nil {
					if arg.Kind == "var" && guardedVars[arg.Name] {
						isGuarded = true
					} else if isStrictlyPositiveNatExpr(arg) {
						isGuarded = true
					}
				}
				if isGuarded {
					st.guardedUses++
					st.guardingThms = append(st.guardingThms, thm.Name)
				} else {
					st.unguardedUses++
				}
			}
		}
	}

	// Build optional Z3 QF_LIA batch queries (capped at 128 queries for fast latency).
	var z3Queries []z3BatchQuery
	const maxZ3Queries = 128

	specSMT := make(map[string]string, len(specs))
	if z3Found {
		for _, sp := range specs {
			if len(z3Queries)+2 > maxZ3Queries {
				break
			}
			// Only translate specs whose binders are Nat/Bool.
			allSimple := true
			for _, b := range sp.Binders {
				if b.Sort != "Nat" && b.Sort != "Bool" {
					allSimple = false
					break
				}
			}
			if !allSimple || sp.Body == nil {
				continue
			}
			unfolded := unfoldTrackedApps(sp.Body, specMap, 2)
			sorts := smtVarSortsForBinders(sp.Binders)
			smtStr, sortOut, ok := exprToSMTLIB2(unfolded, sorts)
			if !ok || sortOut != smtSortBool {
				continue
			}
			specSMT[sp.Name] = smtStr
			z3Queries = append(z3Queries,
				z3BatchQuery{
					id:         "spec_sat:" + sp.Name,
					decls:      sp.Binders,
					assertions: []string{smtStr},
				},
				z3BatchQuery{
					id:         "spec_notsat:" + sp.Name,
					decls:      sp.Binders,
					assertions: []string{fmt.Sprintf("(not %s)", smtStr)},
				},
			)

			// If Padoa candidate with guarded-only theorem usage, add unbounded Padoa separation check.
			if pi := padoaInfo[sp.Name]; pi != nil {
				st := usage[sp.Name]
				if st != nil && st.guardedUses > 0 && st.unguardedUses == 0 && len(z3Queries)+3 <= maxZ3Queries {
					rID := smtIdent(pi.paramNm)
					// Construct P_alt by flipping the zero arm to false.
					altBody := *sp.Body
					altBody.Args = append([]*RefutoExpr(nil), sp.Body.Args...)
					altBody.Args[1] = &RefutoExpr{Kind: "bot"}
					altSMT, altSort, okAlt := exprToSMTLIB2(&altBody, sorts)
					if okAlt && altSort == smtSortBool {
						z3Queries = append(z3Queries,
							z3BatchQuery{
								id:         "padoa_agree:" + sp.Name,
								decls:      sp.Binders,
								assertions: []string{fmt.Sprintf("(>= %s 1)", rID), fmt.Sprintf("(not (= %s %s))", smtStr, altSMT)},
							},
							z3BatchQuery{
								id:         "padoa_sep:" + sp.Name,
								decls:      sp.Binders,
								assertions: []string{fmt.Sprintf("(= %s 0)", rID), fmt.Sprintf("(not (= %s %s))", smtStr, altSMT)},
							},
						)
					}
				}
			}
		}

		// Theorem antecedent satisfiability queries (for positive conclusions only).
		for _, thm := range theorems {
			if len(z3Queries)+1 > maxZ3Queries {
				break
			}
			if len(thm.Hypotheses) == 0 || isDisproofConclusion(thm.Conclusion) {
				continue
			}
			sorts := smtVarSortsForBinders(thm.Binders)
			var hypSMTs []string
			for _, h := range thm.Hypotheses {
				uf := unfoldTrackedApps(h, specMap, 2)
				s, st, ok := exprToSMTLIB2(uf, sorts)
				if ok && st == smtSortBool {
					hypSMTs = append(hypSMTs, s)
				}
			}
			if len(hypSMTs) == 0 {
				continue
			}
			z3Queries = append(z3Queries, z3BatchQuery{
				id:         "thm_ant:" + thm.Name,
				decls:      thm.Binders,
				assertions: hypSMTs,
			})
		}
	}

	var z3Results map[string]string
	if z3Found && len(z3Queries) > 0 {
		resMap, count, zErr := runZ3Batch(ctx, z3Path, z3Queries)
		if zErr == nil && count > 0 {
			z3Results = resMap
			k8.Z3Used = true
			k8.Z3Checks = count
		} else if z3Mode == Z3ModeRequire {
			rep.Kernel8Refuto = k8
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel8 refuto: required z3 escalation failed: %v", zErr))
			return
		}
	}

	var findings []Kernel8Finding
	var advisories []Kernel8Advisory
	refutedSpecs := make(map[string]bool)

	isUnreferencedFinBoolData := func(sp k8SpecPayload, st *predUsageStats) bool {
		if sp.RetSort != "Bool" || len(sp.Binders) == 0 {
			return false
		}
		if st != nil && st.totalUses > 0 {
			return false
		}
		for _, b := range sp.Binders {
			if b.Sort != "Fin" {
				return false
			}
		}
		return true
	}

	// 1. Evaluate every tracked Spec Prop/Bool definition.
	for _, sp := range specs {
		varSorts := make(map[string]string, len(sp.Binders))
		for _, b := range sp.Binders {
			varSorts[b.Name] = b.Sort
		}
		st := usage[sp.Name]
		posOnly := st != nil && st.posCount > 0 && st.negCount == 0 && st.bothCnt == 0
		negOnly := st != nil && st.negCount > 0 && st.posCount == 0 && st.bothCnt == 0
		polStr := "both"
		if posOnly {
			polStr = "pos"
		} else if negOnly {
			polStr = "neg"
		}

		// 1a. Check Padoa-separation guarded zero-override first.
		if pi := padoaInfo[sp.Name]; pi != nil && st != nil && st.guardedUses > 0 && st.unguardedUses == 0 {
			z3Conf := z3Results["padoa_agree:"+sp.Name] == "unsat" && z3Results["padoa_sep:"+sp.Name] == "sat"
			guardList := DedupStrings(st.guardingThms)
			slices.Sort(guardList)
			findings = append(findings, Kernel8Finding{
				Kind:        "refuted_padoa_underconstrained",
				Declaration: sp.Name,
				Module:      sp.Module,
				Polarity:    polStr,
				Detail:      fmt.Sprintf("compiled .olean %s overrides %s = 0 to True while all %d retained theorem use(s) %v guard %s >= 1 without covering %s = 0", pi.mode, pi.paramNm, st.guardedUses, guardList, pi.paramNm, pi.paramNm),
				Z3Confirmed: z3Conf,
				Witness:     fmt.Sprintf("%s=0 separates P_orig(0,...)=True from P_alt(0,...)=False", pi.paramNm),
			})
			refutedSpecs[sp.Name] = true
			k8.Classification.RefutedVacuous++
			continue
		}

		// 1b. Determine provable triviality (triv_true / triv_false) vs witnessed non-triviality.
		unfolded := unfoldTrackedApps(sp.Body, specMap, 2)
		structTri := evalStructural(unfolded, varSorts)
		fin := probeFiniteDomain(sp.Binders, unfolded)
		z3Sat := z3Results["spec_sat:"+sp.Name]
		z3NotSat := z3Results["spec_notsat:"+sp.Name]

		isTrivTrue := false
		isTrivFalse := false
		z3Conf := false

		// Constant-returning parameterized Bool predicate (e.g. `def p (x : Nat) : Bool := true`).
		isParamConstBool := sp.RetSort == "Bool" && len(sp.Binders) > 0 && (structTri == triTrue || structTri == triFalse)

		if structTri == triTrue {
			isTrivTrue = true
		} else if structTri == triFalse {
			isTrivFalse = true
		}

		if z3NotSat == "unsat" {
			isTrivTrue = true
			z3Conf = true
		}
		if z3Sat == "unsat" {
			isTrivFalse = true
			z3Conf = true
		}

		if !isTrivTrue && !isTrivFalse && fin.allDecided && fin.complete {
			if fin.sawTrue && !fin.sawFalse {
				isTrivTrue = true
			} else if fin.sawFalse && !fin.sawTrue {
				isTrivFalse = true
			}
		}

		// Polarity-aware refutation (Refuto Corollary 3).
		// Sound theorem-linked hygiene: an unreferenced concrete Fin-indexed Bool
		// fixture (e.g. `Fin 3 -> Bool := fun _ => true` bitmask data witness) that
		// never appears as a safety predicate in any theorem is reported transparently
		// as an advisory (`UNREFERENCED_CONCRETE_BOOL_DATA`) rather than a vacuity
		// false positive. All Prop predicates, all theorem-referenced Bool predicates,
		// and all non-Fin parameterized Bool predicates remain strictly fail-closed.
		if (isTrivTrue || isTrivFalse) && isUnreferencedFinBoolData(sp, st) {
			advisories = append(advisories, Kernel8Advisory{
				Kind:        "UNREFERENCED_CONCRETE_BOOL_DATA",
				Declaration: sp.Name,
				Module:      sp.Module,
				Detail:      fmt.Sprintf("compiled .olean concrete Fin->Bool fixture %s is constant but never referenced as a predicate in any audited theorem", sp.Name),
			})
			k8.Classification.UnverifiedQuantifiedComplex++
			continue
		}
		if isTrivTrue && (posOnly || (isParamConstBool && !negOnly)) {
			findings = append(findings, Kernel8Finding{
				Kind:        "refuted_triv_true_pos",
				Declaration: sp.Name,
				Module:      sp.Module,
				Polarity:    polStr,
				Detail:      fmt.Sprintf("compiled .olean %s predicate %s evaluates trivially to True in positive polarity", sp.RetSort, sp.Name),
				Z3Confirmed: z3Conf,
				Witness:     "∀ inputs, P(inputs) = True",
			})
			refutedSpecs[sp.Name] = true
			k8.Classification.RefutedVacuous++
			continue
		}
		if isTrivFalse && (negOnly || (isParamConstBool && !posOnly)) {
			findings = append(findings, Kernel8Finding{
				Kind:        "refuted_triv_false_neg",
				Declaration: sp.Name,
				Module:      sp.Module,
				Polarity:    polStr,
				Detail:      fmt.Sprintf("compiled .olean %s predicate %s evaluates trivially to False in negative polarity", sp.RetSort, sp.Name),
				Z3Confirmed: z3Conf,
				Witness:     "∀ inputs, P(inputs) = False",
			})
			refutedSpecs[sp.Name] = true
			k8.Classification.RefutedVacuous++
			continue
		}

		// Honest non-vacuity witness classification.
		if (fin.allDecided && fin.sawTrue && fin.sawFalse) || (z3Sat == "sat" && z3NotSat == "sat") {
			k8.Classification.Witnessed++
		} else {
			k8.Classification.UnverifiedQuantifiedComplex++
		}
	}

	// 2. Evaluate headline theorem antecedents for vacuous unsatisfiability.
	for _, thm := range theorems {
		if len(thm.Hypotheses) == 0 || isDisproofConclusion(thm.Conclusion) {
			if len(thm.Hypotheses) == 0 && thm.Conclusion != nil && thm.Conclusion.Kind == "exists" {
				k8.Classification.Witnessed++
			}
			continue
		}
		varSorts := make(map[string]string, len(thm.Binders))
		for _, b := range thm.Binders {
			varSorts[b.Name] = b.Sort
		}

		// Unfold tracked spec predicates inside hypotheses and form their conjunction.
		unfoldedHyps := make([]*RefutoExpr, len(thm.Hypotheses))
		for i, h := range thm.Hypotheses {
			unfoldedHyps[i] = unfoldTrackedApps(h, specMap, 2)
		}

		antUnsat := false
		z3Conf := false
		detail := ""

		// 2a. Structural check on each hypothesis and pairwise contradictions.
		for _, h := range unfoldedHyps {
			if evalStructural(h, varSorts) == triFalse {
				antUnsat = true
				detail = fmt.Sprintf("compiled .olean theorem %s has structurally unsatisfiable antecedent", thm.Name)
				break
			}
		}
		if !antUnsat {
			for i := 0; i < len(unfoldedHyps) && !antUnsat; i++ {
				for j := i + 1; j < len(unfoldedHyps); j++ {
					if isDirectContradictionPair(unfoldedHyps[i], unfoldedHyps[j]) {
						antUnsat = true
						detail = fmt.Sprintf("compiled .olean theorem %s has mutually contradictory antecedents", thm.Name)
						break
					}
				}
			}
		}

		// 2b. Z3 QF_LIA confirmation on translatable antecedents.
		if z3Results["thm_ant:"+thm.Name] == "unsat" {
			antUnsat = true
			z3Conf = true
			if detail == "" {
				detail = fmt.Sprintf("Z3 QF_LIA proved compiled .olean theorem %s antecedent unsatisfiable", thm.Name)
			}
		}

		// 2c. Complete finite-domain check when all hypotheses are pure Nat/Bool.
		if !antUnsat && len(unfoldedHyps) > 0 {
			conj := unfoldedHyps[0]
			for i := 1; i < len(unfoldedHyps); i++ {
				conj = &RefutoExpr{Kind: "and", Args: []*RefutoExpr{conj, unfoldedHyps[i]}}
			}
			fin := probeFiniteDomain(thm.Binders, conj)
			if fin.allDecided && fin.complete && !fin.sawTrue && fin.sawFalse {
				antUnsat = true
				detail = fmt.Sprintf("complete finite-domain evaluation proved compiled .olean theorem %s antecedent unsatisfiable", thm.Name)
			}
		}

		if antUnsat {
			findings = append(findings, Kernel8Finding{
				Kind:        "refuted_vacuous_antecedent",
				Declaration: thm.Name,
				Module:      thm.Module,
				Polarity:    "theorem",
				Detail:      detail,
				Z3Confirmed: z3Conf,
				Witness:     "antecedent conjunction is UNSAT",
			})
			k8.Classification.RefutedVacuous++
		} else if z3Results["thm_ant:"+thm.Name] == "sat" {
			k8.Classification.Witnessed++
		} else {
			k8.Classification.UnverifiedQuantifiedComplex++
		}
	}

	k8.Findings = findings
	k8.Advisories = advisories
	k8.RefutedCount = len(findings)
	if k8.RefutedCount == 0 {
		k8.Status = "PASS_REFUTO_CLEAN"
		rep.KernelsPassed = DedupStrings(append(rep.KernelsPassed, "kernel8-refuto"))
		slices.Sort(rep.KernelsPassed)
	} else {
		k8.Status = "FAIL_REFUTO_VACUOUS"
		for _, f := range findings {
			rep.Violations = append(rep.Violations, fmt.Sprintf("kernel8 refuto %s in %s (%s): %s", f.Kind, f.Module, f.Declaration, f.Detail))
		}
	}
	rep.Kernel8Refuto = k8
}

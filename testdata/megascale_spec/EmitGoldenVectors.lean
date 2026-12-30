import MegascaleVerify.Spec.MegascaleSpec

open MegascaleVerify.Spec

private def verdictToString : KernelVerdict → String
  | KernelVerdict.pass => "PASS"
  | KernelVerdict.reject => "REJECT"
  | KernelVerdict.noVerdictOOM => "NO_VERDICT_OOM"
  | KernelVerdict.noVerdictExportLimit => "NO_VERDICT_EXPORT_LIMIT"
  | KernelVerdict.noVerdictUnsupported => "NO_VERDICT_UNSUPPORTED_FEATURE"

private def boolToJson (b : Bool) : String :=
  if b then "true" else "false"

private def quoteJson (s : String) : String :=
  "\"" ++ s ++ "\""

private def joinComma (xs : List String) : String :=
  String.intercalate ", " xs

private def boolListToJson (bs : List Bool) : String :=
  "[" ++ joinComma (bs.map boolToJson) ++ "]"

private def verdictListToJson (vs : List KernelVerdict) : String :=
  "[" ++ joinComma (vs.map (fun v => quoteJson (verdictToString v))) ++ "]"

/-- Build deterministic multi-word bitmask of length `len` with bits set at `kept`. -/
private def buildMask (len : Nat) (kept : List Nat) : List Bool :=
  (List.range len).map (fun i => kept.contains i)

private def emitVerdictCases : String :=
  let cases : List (String × Nat × Bool × Bool × Bool × Bool) := [
    ("clean_pass", 0, false, false, false, false),
    ("over_byte_cap_overrides_exit0", 0, true, false, false, false),
    ("con_ron_arena_capacity_decline", 2, false, true, false, false),
    ("con_leche_reflexive_decline", 2, false, false, false, true),
    ("oom_exit_137", 137, false, false, true, false),
    ("arena_cap_beats_oom", 137, false, true, true, false),
    ("oom_beats_reflexive", 2, false, false, true, true),
    ("genuine_type_mismatch_reject", 1, false, false, false, false)
  ]
  let rows := cases.map fun (id, ec, ob, ac, oom, refl) =>
    let got := classifyKernelVerdict ec ob ac oom refl
    "    {\"id\": " ++ quoteJson id ++
    ", \"exit_code\": " ++ toString ec ++
    ", \"over_byte_cap\": " ++ boolToJson ob ++
    ", \"arena_cap\": " ++ boolToJson ac ++
    ", \"oom\": " ++ boolToJson oom ++
    ", \"reflexive_decline\": " ++ boolToJson refl ++
    ", \"expected_verdict\": " ++ quoteJson (verdictToString got) ++ "}"
  "[\n" ++ String.intercalate ",\n" rows ++ "\n  ]"

private def emitQuorumCases : String :=
  let cases : List (String × Nat × List KernelVerdict) := [
    ("all_4_pass_sealed", 4, [.pass, .pass, .pass, .pass]),
    ("three_pass_one_export_limit", 4, [.pass, .pass, .pass, .noVerdictExportLimit]),
    ("three_pass_one_unsupported", 4, [.pass, .pass, .pass, .noVerdictUnsupported]),
    ("three_pass_one_oom", 4, [.pass, .pass, .pass, .noVerdictOOM]),
    ("three_pass_one_reject", 4, [.pass, .pass, .pass, .reject]),
    ("zero_required_fail_closed", 0, [.pass])
  ]
  let rows := cases.map fun (id, req, outs) =>
    let sealed := quorumSealed req outs
    "    {\"id\": " ++ quoteJson id ++
    ", \"required\": " ++ toString req ++
    ", \"outcomes\": " ++ verdictListToJson outs ++
    ", \"expected_sealed\": " ++ boolToJson sealed ++
    ", \"expected_passed\": " ++ toString (countVerdict .pass outs) ++
    ", \"expected_rejected\": " ++ toString (countVerdict .reject outs) ++
    ", \"expected_oom\": " ++ toString (countVerdict .noVerdictOOM outs) ++
    ", \"expected_export_limit\": " ++ toString (countVerdict .noVerdictExportLimit outs) ++
    ", \"expected_unsupported\": " ++ toString (countVerdict .noVerdictUnsupported outs) ++ "}"
  "[\n" ++ String.intercalate ",\n" rows ++ "\n  ]"

private def emitRank1Cases : String :=
  let multiWordKept : List Nat := [0, 1, 7, 63, 64, 65, 99, 127, 128, 135]
  let multiMask := buildMask 140 multiWordKept
  let smallMask := buildMask 8 [1, 3, 4, 7]
  let cases : List (String × List Bool × Nat) := [
    ("small_idx_0", smallMask, 0),
    ("small_idx_4", smallMask, 4),
    ("small_idx_7", smallMask, 7),
    ("word_boundary_63", multiMask, 63),
    ("word_boundary_64", multiMask, 64),
    ("word_boundary_65", multiMask, 65),
    ("word_boundary_127", multiMask, 127),
    ("word_boundary_128", multiMask, 128),
    ("word_boundary_135", multiMask, 135),
    ("word_boundary_past_end", multiMask, 140)
  ]
  let rows := cases.map fun (id, mask, idx) =>
    "    {\"id\": " ++ quoteJson id ++
    ", \"mask\": " ++ boolListToJson mask ++
    ", \"idx\": " ++ toString idx ++
    ", \"expected_rank1\": " ++ toString (rank1 mask idx) ++
    ", \"expected_popcount\": " ++ toString (popcount mask) ++ "}"
  "[\n" ++ String.intercalate ",\n" rows ++ "\n  ]"

private def emitArenaCases : String :=
  let cases : List (String × Nat × Nat) := [
    ("unlimited_cap_zero", 100000, 0),
    ("under_budget", 49999999, 50000000),
    ("exact_budget", 50000000, 50000000),
    ("over_budget_by_one", 50000001, 50000000),
    ("small_over_budget", 500, 100)
  ]
  let rows := cases.map fun (id, exprs, cap) =>
    "    {\"id\": " ++ quoteJson id ++
    ", \"sliced_exprs\": " ++ toString exprs ++
    ", \"cap\": " ++ toString cap ++
    ", \"expected_allowed\": " ++ boolToJson (arenaBudgetAllows exprs cap) ++ "}"
  "[\n" ++ String.intercalate ",\n" rows ++ "\n  ]"

private def emitSpecConeCases : String :=
  let mkState (tr : Nat) (im : Bool) (dk uw eps tp ts el me ur cd : Nat) : SpecConeState :=
    { trustRank := tr, importsMathlib := im, disabledKernels := dk, unwitnessedThms := uw,
      epsCount := eps, tprodCount := tp, tsumCount := ts, elabCount := el, modEnvCount := me,
      uncoveredRoots := ur, customDefsTotal := cd, maxSpecRatioPct := 500, thmDenom := 1 }
  let cases : List (String × SpecConeState) := [
    ("pure_init_clean", mkState 0 false 0 0 0 0 0 0 0 0 1),
    ("classical_epsilon_trap", mkState 0 false 0 0 1 0 0 0 0 0 1),
    ("tprod_trap", mkState 0 false 0 0 0 1 0 0 0 0 1),
    ("elab_modify_env_trap", mkState 0 false 0 0 0 0 0 1 1 0 1),
    ("uncovered_lakefile_roots_trap", mkState 0 false 0 0 0 0 0 0 0 2 1),
    ("disabled_nanoda_trap", mkState 0 false 1 0 0 0 0 0 0 0 1),
    ("mathlib_import_quarantine", mkState 1 true 0 0 0 0 0 0 0 0 1)
  ]
  let rows := cases.map fun (id, st) =>
    "    {\"id\": " ++ quoteJson id ++
    ", \"trust_rank\": " ++ toString st.trustRank ++
    ", \"imports_mathlib\": " ++ boolToJson st.importsMathlib ++
    ", \"disabled_kernels\": " ++ toString st.disabledKernels ++
    ", \"unwitnessed_thms\": " ++ toString st.unwitnessedThms ++
    ", \"eps_count\": " ++ toString st.epsCount ++
    ", \"tprod_count\": " ++ toString st.tprodCount ++
    ", \"tsum_count\": " ++ toString st.tsumCount ++
    ", \"elab_count\": " ++ toString st.elabCount ++
    ", \"mod_env_count\": " ++ toString st.modEnvCount ++
    ", \"uncovered_roots\": " ++ toString st.uncoveredRoots ++
    ", \"expected_sealed\": " ++ boolToJson (specSealed st) ++
    ", \"expected_bm6_admitted\": " ++ boolToJson (bm6Admitted st) ++ "}"
  "[\n" ++ String.intercalate ",\n" rows ++ "\n  ]"

private def emitLexCases : String :=
  let cases : List (String × Nat × Nat × Nat × Nat) := [
    ("earlier_theorem", 0, 2, 1, 0),
    ("same_theorem_earlier_conjunct", 2, 0, 2, 1),
    ("self_cycle_blocked", 2, 1, 2, 1),
    ("same_theorem_later_conjunct_blocked", 2, 2, 2, 1),
    ("later_theorem_blocked", 3, 0, 1, 5)
  ]
  let rows := cases.map fun (id, wr, wc, tr, tc) =>
    "    {\"id\": " ++ quoteJson id ++
    ", \"w_rank\": " ++ toString wr ++
    ", \"w_conj\": " ++ toString wc ++
    ", \"t_rank\": " ++ toString tr ++
    ", \"t_conj\": " ++ toString tc ++
    ", \"expected_allowed\": " ++ boolToJson (strictLexLt wr wc tr tc) ++ "}"
  "[\n" ++ String.intercalate ",\n" rows ++ "\n  ]"

def main : IO Unit := do
  let payload :=
    "{\n" ++
    "  \"schema_version\": \"palomar.megascale.golden_vectors.v1\",\n" ++
    "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
    "  \"verdict_cases\": " ++ emitVerdictCases ++ ",\n" ++
    "  \"quorum_cases\": " ++ emitQuorumCases ++ ",\n" ++
    "  \"rank1_cases\": " ++ emitRank1Cases ++ ",\n" ++
    "  \"arena_cases\": " ++ emitArenaCases ++ ",\n" ++
    "  \"lex_cases\": " ++ emitLexCases ++ ",\n" ++
    "  \"speccone_cases\": " ++ emitSpecConeCases ++ "\n" ++
    "}\n"
  IO.FS.createDirAll "artifacts"
  IO.FS.writeFile "artifacts/golden_vectors.json" payload
  IO.println "wrote artifacts/golden_vectors.json"

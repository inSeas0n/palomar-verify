package palomar

// Version is the semantic release version of palomar-verify.
const Version = "1.1.0"

// Kernel7SchemaVersion identifies the QED_LEAF Kernel #7 receipt schema.
const Kernel7SchemaVersion = "palomar.kernel7.qed_leaf.go.v1"

// Kernel8SchemaVersion identifies the compiled-.olean Expr Refuto Kernel #8 receipt schema.
const Kernel8SchemaVersion = "palomar.kernel8.refuto.go.v1"

// Supported audit execution modes and kernel selectors.
const (
	// ModeFull8 runs all 8 Palomar verification kernels (K1..K5 + K6 + K7 + K8 Refuto).
	ModeFull8 = "full8"
	// ModeFull7 is a backward-compatible alias running Palomar 8/8 by default.
	ModeFull7 = "full7"
	// ModeLeanK167 runs Lean 4 K1 + K6 + K7 + K8 without requiring external
	// Rust/C++ NDJSON replay binaries. Palomar7KernelPassed and
	// Palomar8KernelPassed are always false in this mode.
	ModeLeanK167 = "lean-k167"

	// Kernel range selectors for `palomar-verify verify --kernels`.
	KernelsAll  = "all"
	Kernels1To5 = "1-5"
	Kernels6To8 = "6-8"

	// Z3 SMT-LIB2 escalation modes for Kernel #8 Refuto.
	Z3ModeAuto    = "auto"
	Z3ModeOff     = "off"
	Z3ModeRequire = "require"
)

// AuditOptions configures a read-only Palomar verification run against RepoPath.
type AuditOptions struct {
	RepoPath                    string
	Mode                        string
	Kernels                     string // all | 1-5 | 6-8 (empty defaults to all)
	CheckContract               bool
	AllowMissingExternalKernels bool
	Z3Mode                      string // auto | off | require (empty defaults to auto)
	KernelBinDir                string
	StripHostPaths              bool
}

// Kernel6Finding records a single statement-closure smuggling dependency from
// an untrusted proof or bug-injection module into a headline theorem statement.
type Kernel6Finding struct {
	Target    string `json:"target"`
	Dep       string `json:"dep"`
	DepModule string `json:"dep_module"`
}

// Kernel6Report summarizes Palomar Kernel #6 (#trusted_closure).
type Kernel6Report struct {
	Status           string           `json:"status"` // PASS_TRUSTED_CLOSURE | FAIL_STATEMENT_SMUGGLING | INCONCLUSIVE
	CheckedTargets   int              `json:"checked_targets"`
	SmuggledCount    int              `json:"smuggled_count"`
	SmuggledFindings []Kernel6Finding `json:"smuggled_findings,omitempty"`
	ZeroWrites       bool             `json:"zero_writes"`
}

// Kernel7Violation records a trust-critical or execution-boundary violation in Kernel #7.
type Kernel7Violation struct {
	Kind        string `json:"kind"` // initialize | implemented_by | extern | unsafe | partial | forbidden_axiom
	Declaration string `json:"declaration"`
	Module      string `json:"module"`
	Detail      string `json:"detail"`
	Severity    string `json:"severity"` // TRUST_CRITICAL | CLI_DRIVER_ONLY
}

// Kernel7Report summarizes Palomar Kernel #7 (QED_LEAF, arXiv:2612.17783 Eq. 1).
type Kernel7Report struct {
	SchemaVersion            string             `json:"schema_version"`
	Outcome                  string             `json:"outcome"` // passed | failed | inconclusive
	AdvisorNonInterference   bool               `json:"advisor_non_interference"`
	Phase1PreImportPassed    bool               `json:"phase1_pre_import_passed"`
	PreImportInitializerHits []string           `json:"pre_import_initializer_hits,omitempty"`
	Phase2CompiledScanned    bool               `json:"phase2_compiled_scanned"`
	ModulesScanned           int                `json:"modules_scanned"`
	DeclsScanned             int                `json:"decls_scanned"`
	TheoremsScanned          int                `json:"theorems_scanned"`
	ZeroAxiomTargets         int                `json:"zero_axiom_targets,omitempty"`
	TrustCriticalViolations  []Kernel7Violation `json:"trust_critical_violations,omitempty"`
	CliDriverPartials        []string           `json:"cli_driver_partials,omitempty"`
}

// Kernel8Finding records a single Refuto Kernel #8 vacuity, triviality,
// or Padoa-separation boundary refutation derived from compiled .olean Expr ASTs.
type Kernel8Finding struct {
	Kind        string `json:"kind"` // refuted_triv_true_pos | refuted_triv_false_neg | refuted_vacuous_antecedent | refuted_padoa_underconstrained
	Declaration string `json:"declaration"`
	Module      string `json:"module"`
	Polarity    string `json:"polarity,omitempty"` // pos | neg | both | theorem
	Detail      string `json:"detail"`
	Z3Confirmed bool   `json:"z3_confirmed,omitempty"`
	Witness     string `json:"witness,omitempty"`
}

// Kernel8Classification records honest non-vacuity witness classification counts.
type Kernel8Classification struct {
	Witnessed                   int `json:"witnessed"`
	UnverifiedQuantifiedComplex int `json:"unverified_quantified_or_complex"`
	RefutedVacuous              int `json:"refuted_vacuous"`
}

// Kernel8Report summarizes Palomar Kernel #8 (compiled-.olean Expr Refuto, arXiv:2612.29792).
type Kernel8Report struct {
	SchemaVersion   string                `json:"schema_version"`
	Status          string                `json:"status"` // PASS_REFUTO_CLEAN | FAIL_REFUTO_VACUOUS | INCONCLUSIVE
	SpecsScanned    int                   `json:"specs_scanned"`
	TheoremsScanned int                   `json:"theorems_scanned"`
	RefutedCount    int                   `json:"refuted_count"`
	Classification  Kernel8Classification `json:"classification"`
	Findings        []Kernel8Finding      `json:"findings,omitempty"`
	Z3Mode          string                `json:"z3_mode"` // auto | off | require
	Z3Used          bool                  `json:"z3_used"`
	Z3Path          string                `json:"z3_path,omitempty"`
	Z3Checks        int                   `json:"z3_checks"`
}

// LeanTrustProfile classifies a verified Lean repository along checking rigor
// (C0..C3, arXiv:2612.19369) and artifact boundary (M | T | A).
type LeanTrustProfile struct {
	CheckingClass    string `json:"checking_class"`    // C0 | C1 | C2 | C3
	ArtifactBoundary string `json:"artifact_boundary"` // M | T | A
	Profile          string `json:"profile"`           // e.g. C3/A, C3/T, C2/T, C0/M
}

// ContractReport summarizes Palomar submission contract checks
// (lean-toolchain, lakefile, lake-manifest.json, Challenge.lean, formalization.yaml, comparator.json).
type ContractReport struct {
	Checked    bool     `json:"checked"`
	Ready      bool     `json:"ready"`
	Missing    []string `json:"missing,omitempty"`
	Advisories []string `json:"advisories,omitempty"`
	Violations []string `json:"violations,omitempty"`
}

// AuditReport is the canonical machine-readable output of palomar-verify.
type AuditReport struct {
	OK                      bool              `json:"ok"`
	Verdict                 string            `json:"verdict"` // PASS | FAIL | INCONCLUSIVE
	Version                 string            `json:"version"`
	Mode                    string            `json:"mode"`
	Kernels                 string            `json:"kernels,omitempty"`
	Repo                    string            `json:"repo"`
	RepoPath                string            `json:"repo_path,omitempty"`
	LeanToolchain           string            `json:"lean_toolchain,omitempty"`
	LeanLexicalClean        bool              `json:"lean_lexical_clean"`
	LeanTotalFiles          int               `json:"lean_total_files"`
	LeanPosFiles            int               `json:"lean_pos_files"`
	LeanNegFiles            int               `json:"lean_neg_files"`
	LeanPosTheorems         int               `json:"lean_pos_theorems"`
	ToolingUnsafeFiles      []string          `json:"tooling_unsafe_files,omitempty"`
	ComparatorHash          string            `json:"comparator_hash,omitempty"`
	KernelsPassed           []string          `json:"kernels_passed"`
	KernelsSkipped          []string          `json:"kernels_skipped,omitempty"`
	ParanoidCheckedFiles    int               `json:"paranoid_checked_files"`
	ParanoidTheoremsChecked int               `json:"paranoid_theorems_checked"`
	Kernel6TrustedClosure   *Kernel6Report    `json:"kernel6_trusted_closure,omitempty"`
	Kernel7QedLeaf          *Kernel7Report    `json:"kernel7_qed_leaf,omitempty"`
	Kernel8Refuto           *Kernel8Report    `json:"kernel8_refuto,omitempty"`
	Contract                *ContractReport   `json:"contract,omitempty"`
	TrustProfile            *LeanTrustProfile `json:"trust_profile,omitempty"`
	Palomar7KernelPassed    bool              `json:"palomar_7kernel_passed"`
	Palomar8KernelPassed    bool              `json:"palomar_8kernel_passed"`
	ZeroWrites              bool              `json:"zero_writes"`
	DurationMs              int64             `json:"duration_ms,omitempty"`
	Violations              []string          `json:"violations"`
}

// SelfTestCaseResult summarizes one fixture verification inside `palomar-verify self-test`.
type SelfTestCaseResult struct {
	ID                    string   `json:"id"`
	Category              string   `json:"category"` // positive | k6 | k7 | k8
	Passed                bool     `json:"passed"`
	Expected              string   `json:"expected"`
	ActualVerdict         string   `json:"actual_verdict"`
	ZeroWrites            bool     `json:"zero_writes"`
	Palomar7KernelPassed  bool     `json:"palomar_7kernel_passed"`
	Palomar8KernelPassed  bool     `json:"palomar_8kernel_passed"`
	Kernel6Status         string   `json:"kernel6_status,omitempty"`
	Kernel7Outcome        string   `json:"kernel7_outcome,omitempty"`
	Phase2CompiledScanned *bool    `json:"phase2_compiled_scanned,omitempty"`
	ZeroAxiomTargets      int      `json:"zero_axiom_targets,omitempty"`
	Kernel8Status         string   `json:"kernel8_status,omitempty"`
	Kernel8Findings       []string `json:"kernel8_findings,omitempty"`
	Z3Used                bool     `json:"z3_used"`
	Z3Checks              int      `json:"z3_checks"`
	Detail                string   `json:"detail,omitempty"`
}

// SelfTestReport is the machine-readable output of `palomar-verify self-test`.
type SelfTestReport struct {
	OK             bool                 `json:"ok"`
	Verdict        string               `json:"verdict"` // PASS | FAIL
	Version        string               `json:"version"`
	PositivePassed bool                 `json:"positive_passed"`
	EscapesCaught  int                  `json:"escapes_caught"`
	EscapesTotal   int                  `json:"escapes_total"`
	Z3Mode         string               `json:"z3_mode"`
	Z3Detected     bool                 `json:"z3_detected"`
	Z3Path         string               `json:"z3_path,omitempty"`
	Positive       SelfTestCaseResult   `json:"positive"`
	Escapes        []SelfTestCaseResult `json:"escapes"`
	DurationMs     int64                `json:"duration_ms,omitempty"`
}

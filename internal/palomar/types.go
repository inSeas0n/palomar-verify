package palomar

// Version is the semantic release version of palomar-verify.
const Version = "1.0.0"

// Kernel7SchemaVersion identifies the QED_LEAF Kernel #7 receipt schema.
const Kernel7SchemaVersion = "palomar.kernel7.qed_leaf.go.v1"

// Supported audit execution modes.
const (
	// ModeFull7 runs all 7 Palomar verification kernels (fail-closed on K1..K7).
	ModeFull7 = "full7"
	// ModeLeanK167 runs Lean 4 K1 + K6 (#trusted_closure) + K7 (QED_LEAF) without
	// requiring external Rust/C++ NDJSON replay binaries. Palomar7KernelPassed is
	// always false in this mode.
	ModeLeanK167 = "lean-k167"
)

// AuditOptions configures a read-only Palomar verification run against RepoPath.
type AuditOptions struct {
	RepoPath       string
	Mode           string
	CheckContract  bool
	KernelBinDir   string
	StripHostPaths bool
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
	TrustCriticalViolations  []Kernel7Violation `json:"trust_critical_violations,omitempty"`
	CliDriverPartials        []string           `json:"cli_driver_partials,omitempty"`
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
	Contract                *ContractReport   `json:"contract,omitempty"`
	TrustProfile            *LeanTrustProfile `json:"trust_profile,omitempty"`
	Palomar7KernelPassed    bool              `json:"palomar_7kernel_passed"`
	ZeroWrites              bool              `json:"zero_writes"`
	DurationMs              int64             `json:"duration_ms,omitempty"`
	Violations              []string          `json:"violations"`
}

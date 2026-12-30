package palomar

// Version is the semantic release version of palomar-verify.
const Version = "1.3.0"

// Kernel7SchemaVersion identifies the QED_LEAF Kernel #7 receipt schema.
const Kernel7SchemaVersion = "palomar.kernel7.qed_leaf.go.v1"

// Kernel8SchemaVersion identifies the compiled-.olean Expr Refuto Kernel #8 receipt schema.
const Kernel8SchemaVersion = "palomar.kernel8.refuto.go.v1"

// Attestation schema & standards constants (in-toto v1 + DSSE v1 + RFC 6962 + C2SP witness).
const (
	AttestationBundleSchemaVersion = "palomar.attestation.bundle.v1"
	SigningKeySchemaVersion        = "palomar.ed25519.key.v1"
	WitnessTrustRootSchemaVersion  = "palomar.witness.trust_root.v1"
	AdmissionPolicySchemaVersion   = "palomar.admission.policy.v1"
	InTotoStatementTypeV1          = "https://in-toto.io/Statement/v1"
	PalomarPredicateTypeV1         = "https://palomar-verify.org/attestation/v1"
	DSSEPayloadTypeInToto          = "application/vnd.in-toto+json"
)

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
	MimallocGenericCollect      int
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
	AxiomsObserved           []string           `json:"axioms_observed,omitempty"`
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

// Kernel8Advisory records a non-blocking informational K8 observation, such as
// an unreferenced concrete Fin-indexed Bool data fixture (e.g. bitmask constant).
type Kernel8Advisory struct {
	Kind        string `json:"kind"` // UNREFERENCED_CONCRETE_BOOL_DATA
	Declaration string `json:"declaration"`
	Module      string `json:"module"`
	Detail      string `json:"detail"`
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
	Advisories      []Kernel8Advisory     `json:"advisories,omitempty"`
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
	OK                      bool                     `json:"ok"`
	Verdict                 string                   `json:"verdict"` // PASS | FAIL | INCONCLUSIVE
	Version                 string                   `json:"version"`
	Mode                    string                   `json:"mode"`
	Kernels                 string                   `json:"kernels,omitempty"`
	Repo                    string                   `json:"repo"`
	RepoPath                string                   `json:"repo_path,omitempty"`
	LeanToolchain           string                   `json:"lean_toolchain,omitempty"`
	LeanLexicalClean        bool                     `json:"lean_lexical_clean"`
	LeanTotalFiles          int                      `json:"lean_total_files"`
	LeanPosFiles            int                      `json:"lean_pos_files"`
	LeanNegFiles            int                      `json:"lean_neg_files"`
	LeanPosTheorems         int                      `json:"lean_pos_theorems"`
	ToolingUnsafeFiles      []string                 `json:"tooling_unsafe_files,omitempty"`
	ComparatorHash          string                   `json:"comparator_hash,omitempty"`
	KernelsPassed           []string                 `json:"kernels_passed"`
	KernelsSkipped          []string                 `json:"kernels_skipped,omitempty"`
	KernelOutcomes          []KernelExecutionOutcome `json:"kernel_outcomes,omitempty"`
	ParanoidCheckedFiles    int                      `json:"paranoid_checked_files"`
	ParanoidTheoremsChecked int                      `json:"paranoid_theorems_checked"`
	Kernel6TrustedClosure   *Kernel6Report           `json:"kernel6_trusted_closure,omitempty"`
	Kernel7QedLeaf          *Kernel7Report           `json:"kernel7_qed_leaf,omitempty"`
	Kernel8Refuto           *Kernel8Report           `json:"kernel8_refuto,omitempty"`
	Contract                *ContractReport          `json:"contract,omitempty"`
	TrustProfile            *LeanTrustProfile        `json:"trust_profile,omitempty"`
	Palomar7KernelPassed    bool                     `json:"palomar_7kernel_passed"`
	Palomar8KernelPassed    bool                     `json:"palomar_8kernel_passed"`
	ZeroWrites              bool                     `json:"zero_writes"`
	DurationMs              int64                    `json:"duration_ms,omitempty"`
	Violations              []string                 `json:"violations"`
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

// AttestationKeyFile stores an Ed25519 signing or witness keypair (zero external deps).
type AttestationKeyFile struct {
	SchemaVersion string `json:"schema_version"`
	KeyID         string `json:"key_id"`
	Name          string `json:"name,omitempty"`
	Algorithm     string `json:"algorithm"` // ed25519
	PublicKeyHex  string `json:"public_key_hex"`
	PrivateKeyHex string `json:"private_key_hex,omitempty"`
}

// InTotoSubject binds a named artifact to its SHA-256 digest in an in-toto v1 statement.
type InTotoSubject struct {
	Name   string            `json:"name"`
	Digest map[string]string `json:"digest"`
}

// PalomarAttestationPredicate carries machine-verified Palomar 8-kernel receipts.
type PalomarAttestationPredicate struct {
	PalomarVerifyVersion string            `json:"palomar_verify_version"`
	Repo                 string            `json:"repo"`
	Verdict              string            `json:"verdict"`
	TrustProfile         string            `json:"trust_profile"`
	Palomar8Passed       bool              `json:"palomar8_passed"`
	KernelsPassed        []string          `json:"kernels_passed"`
	K6Status             string            `json:"k6_status"`
	K6Smuggled           int               `json:"k6_smuggled"`
	K7Outcome            string            `json:"k7_outcome"`
	K7Theorems           int               `json:"k7_theorems"`
	K8Status             string            `json:"k8_status"`
	K8Z3Checks           int               `json:"k8_z3_checks"`
	K8RefutedCount       int               `json:"k8_refuted_count"`
	AxiomsObserved       []string          `json:"axioms_observed"`
	TcbPct               float64           `json:"tcb_pct"`
	HostPathsClean       bool              `json:"host_paths_clean"`
	ComparatorHash       string            `json:"comparator_hash,omitempty"`
	UpstreamPinSHA256    string            `json:"upstream_pin_sha256,omitempty"`
	Metadata             map[string]string `json:"metadata,omitempty"`
}

// InTotoStatementV1 is the standards-compliant in-toto Statement v1 envelope payload.
type InTotoStatementV1 struct {
	Type          string                      `json:"_type"`
	Subject       []InTotoSubject             `json:"subject"`
	PredicateType string                      `json:"predicateType"`
	Predicate     PalomarAttestationPredicate `json:"predicate"`
}

// DSSESignature holds one Ed25519 signature over DSSE v1 PAE(payloadType, payload).
type DSSESignature struct {
	KeyID string `json:"keyid"`
	Sig   string `json:"sig"` // base64(ed25519 signature)
}

// DSSEEnvelope is the Dead Simple Signing Envelope v1 container.
type DSSEEnvelope struct {
	PayloadType string          `json:"payloadType"`
	Payload     string          `json:"payload"` // base64(canonical in-toto JSON)
	Signatures  []DSSESignature `json:"signatures"`
}

// TransparencyProof anchors a DSSE envelope in an RFC 6962 0x00/0x01 Merkle log.
type TransparencyProof struct {
	LeafHash  string   `json:"leaf_hash"`
	TreeSize  uint64   `json:"tree_size"`
	LeafIndex uint64   `json:"leaf_index"`
	RootHash  string   `json:"root_hash"`
	AuditPath []string `json:"audit_path"`
}

// WitnessCosignature holds one distinct witness Ed25519 signature over the checkpoint note.
type WitnessCosignature struct {
	KeyID        string `json:"key_id"`
	PublicKeyHex string `json:"public_key_hex"`
	SigHex       string `json:"sig_hex"`
}

// WitnessCheckpoint is a C2SP-style signed tree head cosigned by a BFT witness quorum.
type WitnessCheckpoint struct {
	Origin       string               `json:"origin"`
	TreeSize     uint64               `json:"tree_size"`
	RootHash     string               `json:"root_hash"`
	Note         string               `json:"note"`
	Cosignatures []WitnessCosignature `json:"cosignatures"`
}

// AttestationBundle is the complete proof-carrying supply-chain attestation bundle.
type AttestationBundle struct {
	SchemaVersion string            `json:"schema_version"`
	DSSE          DSSEEnvelope      `json:"dsse"`
	Transparency  TransparencyProof `json:"transparency"`
	Checkpoint    WitnessCheckpoint `json:"checkpoint"`
}

// TrustedKeyEntry registers a trusted Ed25519 public key in a WitnessTrustRoot.
type TrustedKeyEntry struct {
	KeyID        string `json:"key_id"`
	Name         string `json:"name,omitempty"`
	PublicKeyHex string `json:"public_key_hex"`
}

// WitnessTrustRoot configures trusted attestation signers and the n >= 3f + 1 witness set.
type WitnessTrustRoot struct {
	SchemaVersion  string            `json:"schema_version"`
	Origin         string            `json:"origin"`
	FByzantine     int               `json:"f_byzantine"`
	TotalWitnesses int               `json:"total_witnesses"`
	MinQuorum      int               `json:"min_quorum"`
	Signers        []TrustedKeyEntry `json:"signers"`
	Witnesses      []TrustedKeyEntry `json:"witnesses"`
}

// AdmissionPolicy configures the 6-lock fail-closed OS / CI admission verifier.
type AdmissionPolicy struct {
	SchemaVersion             string   `json:"schema_version"`
	MinKernels                int      `json:"min_kernels"`
	RequirePalomar8           bool     `json:"require_palomar8"`
	MaxTcbPct                 float64  `json:"max_tcb_pct"`
	RequireK8Clean            bool     `json:"require_k8_clean"`
	RequireK7Passed           bool     `json:"require_k7_passed"`
	RequireZeroSmuggled       bool     `json:"require_zero_smuggled"`
	AllowedAxioms             []string `json:"allowed_axioms"`
	RequireHostPathsClean     bool     `json:"require_host_paths_clean"`
	PinnedTreeSize            uint64   `json:"pinned_tree_size"`
	RequireSubjectFilesOnDisk bool     `json:"require_subject_files_on_disk"`
}

// AttestationVerifyLocks reports the exact 6-lock boolean breakdown.
type AttestationVerifyLocks struct {
	Lock1SubjectsOK bool `json:"lock1_subjects_ok"`
	Lock2DSSEOK     bool `json:"lock2_dsse_ok"`
	Lock3MerkleOK   bool `json:"lock3_merkle_ok"`
	Lock4QuorumOK   bool `json:"lock4_quorum_ok"`
	Lock5PolicyOK   bool `json:"lock5_policy_ok"`
	Lock6HygieneOK  bool `json:"lock6_hygiene_ok"`
}

// AttestationVerifyReport is the fail-closed output of `palomar-verify verify-attestation`.
type AttestationVerifyReport struct {
	OK                     bool                         `json:"ok"`
	Admitted               bool                         `json:"admitted"`
	Verdict                string                       `json:"verdict"` // ADMIT | DENY
	Version                string                       `json:"version"`
	Locks                  AttestationVerifyLocks       `json:"locks"`
	SubjectsVerified       int                          `json:"subjects_verified"`
	DistinctWitnessesValid int                          `json:"distinct_witnesses_valid"`
	RequiredWitnessQuorum  int                          `json:"required_witness_quorum"`
	TreeSize               uint64                       `json:"tree_size"`
	RootHash               string                       `json:"root_hash,omitempty"`
	Predicate              *PalomarAttestationPredicate `json:"predicate,omitempty"`
	Violations             []string                     `json:"violations"`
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

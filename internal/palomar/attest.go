package palomar

import (
	"bytes"
	"context"
	"crypto/ed25519"
	"crypto/rand"
	"crypto/sha256"
	"encoding/base64"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math/bits"
	"os"
	"path/filepath"
	"slices"
	"strings"
)

// KeyIDFromPublicKey computes the deterministic 16-hex key identifier for an Ed25519 public key.
func KeyIDFromPublicKey(pub ed25519.PublicKey) string {
	h := sha256.New()
	_, _ = h.Write([]byte("palomar-ed25519-v1\x00"))
	_, _ = h.Write(pub)
	return hex.EncodeToString(h.Sum(nil))[:16]
}

// GenerateSigningKeyPair generates a fresh Ed25519 keypair using crypto/rand (zero external deps).
func GenerateSigningKeyPair(name string) (*AttestationKeyFile, error) {
	pub, priv, err := ed25519.GenerateKey(rand.Reader)
	if err != nil {
		return nil, fmt.Errorf("generate ed25519 keypair: %w", err)
	}
	return &AttestationKeyFile{
		SchemaVersion: SigningKeySchemaVersion,
		KeyID:         KeyIDFromPublicKey(pub),
		Name:          strings.TrimSpace(name),
		Algorithm:     "ed25519",
		PublicKeyHex:  hex.EncodeToString(pub),
		PrivateKeyHex: hex.EncodeToString(priv),
	}, nil
}

// PublicOnly returns a redacted copy of k with PrivateKeyHex stripped.
func (k *AttestationKeyFile) PublicOnly() AttestationKeyFile {
	return AttestationKeyFile{
		SchemaVersion: k.SchemaVersion,
		KeyID:         k.KeyID,
		Name:          k.Name,
		Algorithm:     k.Algorithm,
		PublicKeyHex:  k.PublicKeyHex,
	}
}

// ParseKeyFile reads and validates an Ed25519 key file JSON from path.
func ParseKeyFile(path string) (*AttestationKeyFile, ed25519.PublicKey, ed25519.PrivateKey, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, nil, nil, fmt.Errorf("read key file %s: %w", path, err)
	}
	var kf AttestationKeyFile
	if err := json.Unmarshal(raw, &kf); err != nil {
		return nil, nil, nil, fmt.Errorf("parse key file %s: %w", path, err)
	}
	if strings.ToLower(strings.TrimSpace(kf.Algorithm)) != "ed25519" {
		return nil, nil, nil, fmt.Errorf("unsupported key algorithm %q in %s (expected ed25519)", kf.Algorithm, path)
	}
	pubBytes, err := hex.DecodeString(strings.TrimSpace(kf.PublicKeyHex))
	if err != nil || len(pubBytes) != ed25519.PublicKeySize {
		return nil, nil, nil, fmt.Errorf("invalid ed25519 public key hex in %s", path)
	}
	pub := ed25519.PublicKey(pubBytes)
	expectedID := KeyIDFromPublicKey(pub)
	if kf.KeyID != "" && kf.KeyID != expectedID {
		return nil, nil, nil, fmt.Errorf("key_id mismatch in %s: got %q want %q", path, kf.KeyID, expectedID)
	}
	kf.KeyID = expectedID

	var priv ed25519.PrivateKey
	if strings.TrimSpace(kf.PrivateKeyHex) != "" {
		privBytes, pErr := hex.DecodeString(strings.TrimSpace(kf.PrivateKeyHex))
		if pErr != nil || len(privBytes) != ed25519.PrivateKeySize {
			return nil, nil, nil, fmt.Errorf("invalid ed25519 private key hex in %s", path)
		}
		priv = ed25519.PrivateKey(privBytes)
		derivedPub := priv.Public().(ed25519.PublicKey)
		if !bytes.Equal(derivedPub, pub) {
			return nil, nil, nil, fmt.Errorf("private key does not match public key in %s", path)
		}
	}
	return &kf, pub, priv, nil
}

// DSSEPreAuthEncode implements DSSE v1 Pre-Authentication Encoding (PAE):
// PAE(type, body) = "DSSEv1 " + len(type) + " " + type + " " + len(body) + " " + body.
func DSSEPreAuthEncode(payloadType string, payload []byte) []byte {
	header := fmt.Sprintf("DSSEv1 %d %s %d ", len(payloadType), payloadType, len(payload))
	out := make([]byte, 0, len(header)+len(payload))
	out = append(out, header...)
	out = append(out, payload...)
	return out
}

// SignDSSE wraps canonical payload bytes in a DSSE v1 envelope signed with Ed25519.
func SignDSSE(payloadType string, payload []byte, signerPriv ed25519.PrivateKey) (*DSSEEnvelope, error) {
	if len(signerPriv) != ed25519.PrivateKeySize {
		return nil, errors.New("invalid ed25519 private key length")
	}
	pub := signerPriv.Public().(ed25519.PublicKey)
	pae := DSSEPreAuthEncode(payloadType, payload)
	sig := ed25519.Sign(signerPriv, pae)
	return &DSSEEnvelope{
		PayloadType: payloadType,
		Payload:     base64.StdEncoding.EncodeToString(payload),
		Signatures: []DSSESignature{
			{
				KeyID: KeyIDFromPublicKey(pub),
				Sig:   base64.StdEncoding.EncodeToString(sig),
			},
		},
	}, nil
}

// VerifyDSSE verifies a DSSE v1 envelope against trusted signer public keys and
// returns the decoded canonical payload bytes.
func VerifyDSSE(env *DSSEEnvelope, trustedSigners []TrustedKeyEntry) ([]byte, error) {
	if env == nil {
		return nil, errors.New("missing DSSE envelope")
	}
	if env.PayloadType != DSSEPayloadTypeInToto {
		return nil, fmt.Errorf("unexpected DSSE payloadType %q (expected %q)", env.PayloadType, DSSEPayloadTypeInToto)
	}
	if len(env.Signatures) == 0 {
		return nil, errors.New("DSSE envelope contains zero signatures")
	}
	payload, err := base64.StdEncoding.DecodeString(env.Payload)
	if err != nil {
		return nil, fmt.Errorf("invalid base64 DSSE payload: %w", err)
	}
	pae := DSSEPreAuthEncode(env.PayloadType, payload)

	trustedByID := make(map[string]ed25519.PublicKey, len(trustedSigners))
	var allTrusted []ed25519.PublicKey
	for _, ts := range trustedSigners {
		pb, dErr := hex.DecodeString(strings.TrimSpace(ts.PublicKeyHex))
		if dErr != nil || len(pb) != ed25519.PublicKeySize {
			continue
		}
		pub := ed25519.PublicKey(pb)
		trustedByID[KeyIDFromPublicKey(pub)] = pub
		if ts.KeyID != "" {
			trustedByID[ts.KeyID] = pub
		}
		allTrusted = append(allTrusted, pub)
	}
	if len(allTrusted) == 0 {
		return nil, errors.New("trust root has zero valid trusted signer public keys")
	}

	for _, sigEntry := range env.Signatures {
		sigBytes, dErr := base64.StdEncoding.DecodeString(strings.TrimSpace(sigEntry.Sig))
		if dErr != nil || len(sigBytes) != ed25519.SignatureSize {
			continue
		}
		if pub, ok := trustedByID[sigEntry.KeyID]; ok {
			if ed25519.Verify(pub, pae, sigBytes) {
				return payload, nil
			}
		}
		for _, pub := range allTrusted {
			if ed25519.Verify(pub, pae, sigBytes) {
				return payload, nil
			}
		}
	}
	return nil, errors.New("no valid trusted Ed25519 signature found over DSSE PAE")
}

// RFC6962LeafHash computes SHA-256(0x00 || data) per RFC 6962 §2.1.
func RFC6962LeafHash(data []byte) [32]byte {
	h := sha256.New()
	_, _ = h.Write([]byte{0x00})
	_, _ = h.Write(data)
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out
}

// RFC6962NodeHash computes SHA-256(0x01 || left || right) per RFC 6962 §2.1.
func RFC6962NodeHash(left, right [32]byte) [32]byte {
	h := sha256.New()
	_, _ = h.Write([]byte{0x01})
	_, _ = h.Write(left[:])
	_, _ = h.Write(right[:])
	var out [32]byte
	copy(out[:], h.Sum(nil))
	return out
}

func largestPowerOfTwoLessThan(n uint64) uint64 {
	if n <= 1 {
		return 0
	}
	return uint64(1) << (bits.Len64(n-1) - 1)
}

func rfc6962SubtreeHash(leaves [][32]byte) [32]byte {
	n := uint64(len(leaves))
	if n == 0 {
		return sha256.Sum256(nil)
	}
	if n == 1 {
		return leaves[0]
	}
	k := largestPowerOfTwoLessThan(n)
	left := rfc6962SubtreeHash(leaves[:k])
	right := rfc6962SubtreeHash(leaves[k:])
	return RFC6962NodeHash(left, right)
}

func rfc6962AuditPath(index uint64, leaves [][32]byte) [][32]byte {
	n := uint64(len(leaves))
	if n <= 1 {
		return nil
	}
	k := largestPowerOfTwoLessThan(n)
	if index < k {
		path := rfc6962AuditPath(index, leaves[:k])
		return append(path, rfc6962SubtreeHash(leaves[k:]))
	}
	path := rfc6962AuditPath(index-k, leaves[k:])
	return append(path, rfc6962SubtreeHash(leaves[:k]))
}

// BuildRFC6962Proof builds an RFC 6962 Merkle transparency inclusion proof for
// leafIndex within rawLeaves (using strict 0x00 leaf / 0x01 interior domain separation).
func BuildRFC6962Proof(rawLeaves [][]byte, leafIndex uint64) (*TransparencyProof, error) {
	if len(rawLeaves) == 0 {
		return nil, errors.New("cannot build RFC 6962 proof for empty leaf set")
	}
	if leafIndex >= uint64(len(rawLeaves)) {
		return nil, fmt.Errorf("leaf index %d out of bounds for tree_size %d", leafIndex, len(rawLeaves))
	}
	hashed := make([][32]byte, len(rawLeaves))
	for i, raw := range rawLeaves {
		hashed[i] = RFC6962LeafHash(raw)
	}
	root := rfc6962SubtreeHash(hashed)
	path := rfc6962AuditPath(leafIndex, hashed)
	pathHex := make([]string, len(path))
	for i, p := range path {
		pathHex[i] = hex.EncodeToString(p[:])
	}
	return &TransparencyProof{
		LeafHash:  hex.EncodeToString(hashed[leafIndex][:]),
		TreeSize:  uint64(len(rawLeaves)),
		LeafIndex: leafIndex,
		RootHash:  hex.EncodeToString(root[:]),
		AuditPath: pathHex,
	}, nil
}

// VerifyRFC6962Inclusion verifies an RFC 6962 Merkle inclusion proof for rawLeafData
// against proof.RootHash using strict 0x00 leaf / 0x01 interior hashing.
func VerifyRFC6962Inclusion(rawLeafData []byte, proof *TransparencyProof) error {
	if proof == nil {
		return errors.New("missing transparency proof")
	}
	if proof.TreeSize == 0 || proof.LeafIndex >= proof.TreeSize {
		return fmt.Errorf("invalid RFC 6962 bounds: leaf_index=%d tree_size=%d", proof.LeafIndex, proof.TreeSize)
	}
	computedLeaf := RFC6962LeafHash(rawLeafData)
	computedLeafHex := hex.EncodeToString(computedLeaf[:])
	if !strings.EqualFold(computedLeafHex, strings.TrimSpace(proof.LeafHash)) {
		return fmt.Errorf("RFC 6962 leaf_hash mismatch: computed=%s recorded=%s", computedLeafHex, proof.LeafHash)
	}
	wantRootBytes, err := hex.DecodeString(strings.TrimSpace(proof.RootHash))
	if err != nil || len(wantRootBytes) != 32 {
		return errors.New("invalid RFC 6962 root_hash hex")
	}

	// RFC 6962 / RFC 9162 §2.1.3.2 bit-walk inclusion verification.
	fn := proof.LeafIndex
	sn := proof.TreeSize - 1
	r := computedLeaf
	for idx, pHex := range proof.AuditPath {
		if sn == 0 {
			return fmt.Errorf("RFC 6962 audit_path has extra unused hash at index %d", idx)
		}
		pb, dErr := hex.DecodeString(strings.TrimSpace(pHex))
		if dErr != nil || len(pb) != 32 {
			return fmt.Errorf("invalid RFC 6962 audit_path[%d] hex", idx)
		}
		var sib [32]byte
		copy(sib[:], pb)
		if (fn&1) == 1 || fn == sn {
			r = RFC6962NodeHash(sib, r)
			for (fn&1) == 0 && fn != 0 {
				fn >>= 1
				sn >>= 1
			}
		} else {
			r = RFC6962NodeHash(r, sib)
		}
		fn >>= 1
		sn >>= 1
	}
	if sn != 0 {
		return fmt.Errorf("RFC 6962 audit_path too short (remaining sn=%d)", sn)
	}
	if !bytes.Equal(r[:], wantRootBytes) {
		return fmt.Errorf("RFC 6962 root_hash mismatch: computed=%s expected=%s", hex.EncodeToString(r[:]), proof.RootHash)
	}
	return nil
}

// FormatCheckpointNote formats a C2SP-style canonical checkpoint note body.
func FormatCheckpointNote(origin string, treeSize uint64, rootHashHex string) string {
	return fmt.Sprintf("%s\n%d\n%s\n", strings.TrimSpace(origin), treeSize, strings.ToLower(strings.TrimSpace(rootHashHex)))
}

// SignWitnessCheckpoint constructs and cosigns a C2SP-style checkpoint with each witness key.
func SignWitnessCheckpoint(origin string, treeSize uint64, rootHashHex string, witnessPrivs []ed25519.PrivateKey) (*WitnessCheckpoint, error) {
	note := FormatCheckpointNote(origin, treeSize, rootHashHex)
	noteBytes := []byte(note)
	cosigs := make([]WitnessCosignature, 0, len(witnessPrivs))
	for _, priv := range witnessPrivs {
		if len(priv) != ed25519.PrivateKeySize {
			return nil, errors.New("invalid witness ed25519 private key length")
		}
		pub := priv.Public().(ed25519.PublicKey)
		sig := ed25519.Sign(priv, noteBytes)
		cosigs = append(cosigs, WitnessCosignature{
			KeyID:        KeyIDFromPublicKey(pub),
			PublicKeyHex: hex.EncodeToString(pub),
			SigHex:       hex.EncodeToString(sig),
		})
	}
	return &WitnessCheckpoint{
		Origin:       strings.TrimSpace(origin),
		TreeSize:     treeSize,
		RootHash:     strings.ToLower(strings.TrimSpace(rootHashHex)),
		Note:         note,
		Cosignatures: cosigs,
	}, nil
}

// ValidateTrustRootBFT enforces the Phase-0 W96-8 BFT invariant:
// n >= 3f + 1 distinct trusted witness keys and min_quorum >= n - f.
func ValidateTrustRootBFT(tr *WitnessTrustRoot) (map[string]ed25519.PublicKey, error) {
	if tr == nil {
		return nil, errors.New("missing witness trust root")
	}
	if tr.FByzantine < 0 {
		return nil, fmt.Errorf("negative f_byzantine=%d", tr.FByzantine)
	}
	distinctPubs := make(map[string]ed25519.PublicKey, len(tr.Witnesses))
	for _, w := range tr.Witnesses {
		pb, err := hex.DecodeString(strings.TrimSpace(w.PublicKeyHex))
		if err != nil || len(pb) != ed25519.PublicKeySize {
			return nil, fmt.Errorf("invalid witness public key hex for %q", w.KeyID)
		}
		canonHex := hex.EncodeToString(pb)
		if _, dup := distinctPubs[canonHex]; dup {
			return nil, fmt.Errorf("duplicate witness public key %s in trust root", canonHex[:16])
		}
		distinctPubs[canonHex] = ed25519.PublicKey(pb)
	}
	n := len(distinctPubs)
	if tr.TotalWitnesses != n {
		return nil, fmt.Errorf("trust root total_witnesses=%d does not match distinct witness count=%d", tr.TotalWitnesses, n)
	}
	if n < 3*tr.FByzantine+1 {
		return nil, fmt.Errorf("trust root violates BFT n >= 3f + 1: n=%d f=%d", n, tr.FByzantine)
	}
	minSafe := n - tr.FByzantine
	if tr.MinQuorum < minSafe || tr.MinQuorum > n {
		return nil, fmt.Errorf("trust root min_quorum=%d violates BFT safety [n-f=%d, n=%d]", tr.MinQuorum, minSafe, n)
	}
	return distinctPubs, nil
}

// VerifyWitnessCheckpoint verifies C2SP note integrity, distinct-witness Ed25519 signatures
// (Sybil-resistant deduplication by raw public key), BFT quorum threshold, and anti-rollback.
func VerifyWitnessCheckpoint(cp *WitnessCheckpoint, tr *WitnessTrustRoot, pinnedTreeSize uint64, expectedRootHex string) (int, error) {
	if cp == nil {
		return 0, errors.New("missing witness checkpoint")
	}
	distinctTrusted, err := ValidateTrustRootBFT(tr)
	if err != nil {
		return 0, err
	}
	if tr.Origin != "" && cp.Origin != tr.Origin {
		return 0, fmt.Errorf("checkpoint origin %q does not match trust root origin %q", cp.Origin, tr.Origin)
	}
	if cp.TreeSize < pinnedTreeSize {
		return 0, fmt.Errorf("checkpoint tree_size rollback detected: tree_size=%d < pinned_tree_size=%d", cp.TreeSize, pinnedTreeSize)
	}
	if !strings.EqualFold(cp.RootHash, expectedRootHex) {
		return 0, fmt.Errorf("checkpoint root_hash %s does not match transparency proof root %s", cp.RootHash, expectedRootHex)
	}
	expectedNote := FormatCheckpointNote(cp.Origin, cp.TreeSize, cp.RootHash)
	if cp.Note != expectedNote {
		return 0, errors.New("checkpoint note does not match canonical origin/tree_size/root_hash fields")
	}

	// Deduplicate strictly by canonical 32-byte public key hex (prevents Sybil key replay).
	seenValidPubs := make(map[string]bool)
	noteBytes := []byte(expectedNote)
	for _, cs := range cp.Cosignatures {
		pb, dErr := hex.DecodeString(strings.TrimSpace(cs.PublicKeyHex))
		if dErr != nil || len(pb) != ed25519.PublicKeySize {
			continue
		}
		canonHex := hex.EncodeToString(pb)
		trustedPub, ok := distinctTrusted[canonHex]
		if !ok {
			continue
		}
		if seenValidPubs[canonHex] {
			// Sybil/duplicate witness signature ignored (never double-counted).
			continue
		}
		sigBytes, sErr := hex.DecodeString(strings.TrimSpace(cs.SigHex))
		if sErr != nil || len(sigBytes) != ed25519.SignatureSize {
			continue
		}
		if ed25519.Verify(trustedPub, noteBytes, sigBytes) {
			seenValidPubs[canonHex] = true
		}
	}
	validCount := len(seenValidPubs)
	if validCount < tr.MinQuorum {
		return validCount, fmt.Errorf("insufficient distinct trusted witness cosignatures: valid=%d < required_quorum=%d", validCount, tr.MinQuorum)
	}
	return validCount, nil
}

// DefaultAdmissionPolicy returns the fail-closed default 6-lock admission policy.
func DefaultAdmissionPolicy() AdmissionPolicy {
	return AdmissionPolicy{
		SchemaVersion:             AdmissionPolicySchemaVersion,
		MinKernels:                8,
		RequirePalomar8:           true,
		MaxTcbPct:                 5.0,
		RequireK8Clean:            true,
		RequireK7Passed:           true,
		RequireZeroSmuggled:       true,
		AllowedAxioms:             []string{"propext"},
		RequireHostPathsClean:     true,
		PinnedTreeSize:            1,
		RequireSubjectFilesOnDisk: true,
	}
}

// AttestOptions configures `palomar-verify attest`.
type AttestOptions struct {
	AuditOpts       AuditOptions
	SignerPriv      ed25519.PrivateKey
	WitnessPrivs    []ed25519.PrivateKey
	WitnessKeys     []AttestationKeyFile // optional full witness set (may exceed WitnessPrivs for t-of-n)
	Origin          string
	FByzantine      int
	PriorLeaves     [][]byte // optional prior transparency log entries before appending this bundle
	ExtraSubjects   []string // relative paths within RepoPath to bind in in-toto subjects
	TcbPctOverride  *float64
	Metadata        map[string]string
}

func sha256FileHex(absPath string) (string, error) {
	raw, err := os.ReadFile(absPath)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(raw)
	return hex.EncodeToString(sum[:]), nil
}

func collectDefaultRepoSubjects(repoPath string, extraRel []string) ([]InTotoSubject, string, error) {
	candidates := []string{
		"SHA256SUMS.txt",
		"comparator.json",
		"artifacts/upstream_pin.json",
	}
	for _, e := range extraRel {
		clean := filepath.ToSlash(filepath.Clean(filepath.FromSlash(strings.TrimSpace(e))))
		if clean == "" || clean == "." || strings.HasPrefix(clean, "../") || clean == ".." || filepath.IsAbs(e) {
			return nil, "", fmt.Errorf("invalid extra subject relative path %q", e)
		}
		candidates = append(candidates, clean)
	}
	candidates = DedupStrings(candidates)
	slices.Sort(candidates)

	var subjects []InTotoSubject
	upstreamPinHash := ""
	for _, rel := range candidates {
		abs := filepath.Join(repoPath, filepath.FromSlash(rel))
		st, err := os.Stat(abs)
		if err != nil || st.IsDir() {
			if slices.Contains(extraRel, rel) {
				return nil, "", fmt.Errorf("requested extra subject missing: %s", rel)
			}
			continue
		}
		dig, hErr := sha256FileHex(abs)
		if hErr != nil {
			return nil, "", fmt.Errorf("hash subject %s: %w", rel, hErr)
		}
		if rel == "artifacts/upstream_pin.json" {
			upstreamPinHash = dig
		}
		subjects = append(subjects, InTotoSubject{
			Name:   rel,
			Digest: map[string]string{"sha256": dig},
		})
	}
	if len(subjects) == 0 {
		// Fallback for minimal Lean repos lacking SHA256SUMS/comparator: bind Challenge.lean or lakefile.toml.
		for _, fb := range []string{"Challenge.lean", "lean/Challenge.lean", "lakefile.toml", "lean/lakefile.toml"} {
			abs := filepath.Join(repoPath, filepath.FromSlash(fb))
			if st, err := os.Stat(abs); err == nil && !st.IsDir() {
				if dig, hErr := sha256FileHex(abs); hErr == nil {
					subjects = append(subjects, InTotoSubject{
						Name:   fb,
						Digest: map[string]string{"sha256": dig},
					})
				}
			}
		}
	}
	if len(subjects) == 0 {
		return nil, "", errors.New("no verifiable subject files found in target repository")
	}
	slices.SortFunc(subjects, func(a, b InTotoSubject) int {
		return strings.Compare(a.Name, b.Name)
	})
	return subjects, upstreamPinHash, nil
}

func detectRepoTcbPct(repoPath string) float64 {
	raw, err := os.ReadFile(filepath.Join(repoPath, "artifacts", "trust_boundary_report.json"))
	if err != nil {
		return 0
	}
	var doc map[string]any
	if json.Unmarshal(raw, &doc) != nil {
		return 0
	}
	for _, key := range []string{"tier1_pct_owned", "tier1_spec_pct", "beta_audit_pct", "tier1_pct"} {
		if v, ok := doc[key].(float64); ok && v >= 0 {
			return v
		}
	}
	if summary, ok := doc["summary"].(map[string]any); ok {
		for _, key := range []string{"tier1_pct_owned", "tier1_spec_pct", "beta_audit_pct", "tier1_pct"} {
			if v, ok := summary[key].(float64); ok && v >= 0 {
				return v
			}
		}
	}
	return 0
}

// BuildAttestationBundle audits opts.AuditOpts.RepoPath (with StripHostPaths=true),
// signs a standards-compliant in-toto v1 / DSSE v1 Ed25519 statement, anchors it in an
// RFC 6962 0x00/0x01 Merkle tree, and cosigns a BFT witness checkpoint.
func BuildAttestationBundle(ctx context.Context, opts AttestOptions) (*AttestationBundle, *WitnessTrustRoot, AuditReport, error) {
	auditOpts := opts.AuditOpts
	auditOpts.StripHostPaths = true
	rep := Audit(ctx, auditOpts)
	if !rep.OK {
		return nil, nil, rep, fmt.Errorf("cannot attest failing repository %q: verdict=%s violations=%v", rep.Repo, rep.Verdict, rep.Violations)
	}
	absRepo, err := filepath.Abs(auditOpts.RepoPath)
	if err != nil {
		return nil, nil, rep, err
	}
	subjects, upstreamPinHash, err := collectDefaultRepoSubjects(absRepo, opts.ExtraSubjects)
	if err != nil {
		return nil, nil, rep, err
	}

	k6Status, k6Smuggled := "SKIPPED", 0
	if rep.Kernel6TrustedClosure != nil {
		k6Status = rep.Kernel6TrustedClosure.Status
		k6Smuggled = rep.Kernel6TrustedClosure.SmuggledCount
	}
	k7Outcome, k7Theorems := "skipped", 0
	var axioms []string
	if rep.Kernel7QedLeaf != nil {
		k7Outcome = rep.Kernel7QedLeaf.Outcome
		k7Theorems = rep.Kernel7QedLeaf.TheoremsScanned
		axioms = append(axioms, rep.Kernel7QedLeaf.AxiomsObserved...)
	}
	if axioms == nil {
		axioms = []string{}
	}
	k8Status, k8Z3, k8Refuted := "SKIPPED", 0, 0
	if rep.Kernel8Refuto != nil {
		k8Status = rep.Kernel8Refuto.Status
		k8Z3 = rep.Kernel8Refuto.Z3Checks
		k8Refuted = rep.Kernel8Refuto.RefutedCount
	}
	profile := "C0/M"
	if rep.TrustProfile != nil {
		profile = rep.TrustProfile.Profile
	}
	tcbPct := detectRepoTcbPct(absRepo)
	if opts.TcbPctOverride != nil {
		tcbPct = *opts.TcbPctOverride
	}

	pred := PalomarAttestationPredicate{
		PalomarVerifyVersion: Version,
		Repo:                 rep.Repo,
		Verdict:              rep.Verdict,
		TrustProfile:         profile,
		Palomar8Passed:       rep.Palomar8KernelPassed,
		KernelsPassed:        rep.KernelsPassed,
		K6Status:             k6Status,
		K6Smuggled:           k6Smuggled,
		K7Outcome:            k7Outcome,
		K7Theorems:           k7Theorems,
		K8Status:             k8Status,
		K8Z3Checks:           k8Z3,
		K8RefutedCount:       k8Refuted,
		AxiomsObserved:       axioms,
		TcbPct:               tcbPct,
		HostPathsClean:       true,
		ComparatorHash:       rep.ComparatorHash,
		UpstreamPinSHA256:    upstreamPinHash,
		Metadata:             opts.Metadata,
	}

	stmt := InTotoStatementV1{
		Type:          InTotoStatementTypeV1,
		Subject:       subjects,
		PredicateType: PalomarPredicateTypeV1,
		Predicate:     pred,
	}
	stmtBytes, err := json.Marshal(stmt)
	if err != nil {
		return nil, nil, rep, fmt.Errorf("marshal in-toto statement: %w", err)
	}
	if reHostPathLeak.Match(stmtBytes) || reUnixHomeLeak.Match(stmtBytes) {
		return nil, nil, rep, errors.New("refusing to attest statement containing host path leak")
	}

	dsseEnv, err := SignDSSE(DSSEPayloadTypeInToto, stmtBytes, opts.SignerPriv)
	if err != nil {
		return nil, nil, rep, err
	}
	dsseCanon, err := json.Marshal(dsseEnv)
	if err != nil {
		return nil, nil, rep, fmt.Errorf("marshal DSSE envelope: %w", err)
	}

	leaves := make([][]byte, 0, len(opts.PriorLeaves)+1)
	leaves = append(leaves, opts.PriorLeaves...)
	leaves = append(leaves, dsseCanon)
	leafIdx := uint64(len(leaves) - 1)

	tProof, err := BuildRFC6962Proof(leaves, leafIdx)
	if err != nil {
		return nil, nil, rep, err
	}

	origin := strings.TrimSpace(opts.Origin)
	if origin == "" {
		origin = "palomar-verify.org/transparency/v1"
	}
	if len(opts.WitnessPrivs) == 0 {
		return nil, nil, rep, errors.New("at least one witness signing key is required")
	}
	cp, err := SignWitnessCheckpoint(origin, tProof.TreeSize, tProof.RootHash, opts.WitnessPrivs)
	if err != nil {
		return nil, nil, rep, err
	}

	// Build matching WitnessTrustRoot.
	signerPub := opts.SignerPriv.Public().(ed25519.PublicKey)
	witnessEntries := make([]TrustedKeyEntry, 0)
	seenW := make(map[string]bool)
	for _, wk := range opts.WitnessKeys {
		ph := strings.ToLower(strings.TrimSpace(wk.PublicKeyHex))
		if ph != "" && !seenW[ph] {
			seenW[ph] = true
			witnessEntries = append(witnessEntries, TrustedKeyEntry{
				KeyID:        wk.KeyID,
				Name:         wk.Name,
				PublicKeyHex: ph,
			})
		}
	}
	for i, wp := range opts.WitnessPrivs {
		pub := wp.Public().(ed25519.PublicKey)
		ph := hex.EncodeToString(pub)
		if !seenW[ph] {
			seenW[ph] = true
			witnessEntries = append(witnessEntries, TrustedKeyEntry{
				KeyID:        KeyIDFromPublicKey(pub),
				Name:         fmt.Sprintf("witness-%d", i+1),
				PublicKeyHex: ph,
			})
		}
	}
	nWit := len(witnessEntries)
	fByz := opts.FByzantine
	if fByz == 0 && nWit >= 4 {
		fByz = (nWit - 1) / 3
	}
	minQ := nWit - fByz
	if minQ < 1 {
		minQ = 1
	}

	tr := &WitnessTrustRoot{
		SchemaVersion:  WitnessTrustRootSchemaVersion,
		Origin:         origin,
		FByzantine:     fByz,
		TotalWitnesses: nWit,
		MinQuorum:      minQ,
		Signers: []TrustedKeyEntry{
			{
				KeyID:        KeyIDFromPublicKey(signerPub),
				Name:         "palomar-attest-signer",
				PublicKeyHex: hex.EncodeToString(signerPub),
			},
		},
		Witnesses: witnessEntries,
	}

	bundle := &AttestationBundle{
		SchemaVersion: AttestationBundleSchemaVersion,
		DSSE:          *dsseEnv,
		Transparency:  *tProof,
		Checkpoint:    *cp,
	}
	return bundle, tr, rep, nil
}

// VerifyAttestationBundle executes the fail-closed 6-lock proof-carrying admission gate:
//   Lock 1: Live on-disk SHA-256 verification of every in-toto v1 subject.
//   Lock 2: DSSE v1 PAE Ed25519 signature verification against trusted signer keys.
//   Lock 3: RFC 6962 0x00/0x01 Merkle inclusion proof verification.
//   Lock 4: t-of-n (n >= 3f + 1, t >= n - f) distinct-witness BFT quorum & anti-rollback.
//   Lock 5: Formal Verification Policy (Palomar kernels, K6/K7/K8, axioms, TCB %).
//   Lock 6: Zero host-path leaks & clean attestation hygiene.
func VerifyAttestationBundle(
	bundle *AttestationBundle,
	trustRoot *WitnessTrustRoot,
	policy AdmissionPolicy,
	repoPath string,
) AttestationVerifyReport {
	out := AttestationVerifyReport{
		OK:         false,
		Admitted:   false,
		Verdict:    "DENY",
		Version:    Version,
		Violations: []string{},
	}
	if trustRoot != nil {
		out.RequiredWitnessQuorum = trustRoot.MinQuorum
	}
	if bundle == nil {
		out.Violations = append(out.Violations, "missing attestation bundle")
		return out
	}
	if bundle.SchemaVersion != AttestationBundleSchemaVersion {
		out.Violations = append(out.Violations, fmt.Sprintf("unsupported bundle schema_version %q", bundle.SchemaVersion))
	}
	out.TreeSize = bundle.Transparency.TreeSize
	out.RootHash = bundle.Transparency.RootHash

	// Lock 6: Zero host-path leaks across entire serialized bundle.
	bundleRaw, mErr := json.Marshal(bundle)
	lock6 := mErr == nil && !reHostPathLeak.Match(bundleRaw) && !reUnixHomeLeak.Match(bundleRaw)
	if !lock6 {
		out.Violations = append(out.Violations, "lock6: attestation bundle contains host path leak")
	}

	// Lock 2: DSSE v1 PAE Ed25519 signature verification.
	var stmt InTotoStatementV1
	var dsseOK bool
	if trustRoot == nil {
		out.Violations = append(out.Violations, "lock2: missing witness trust root")
	} else {
		payloadBytes, dErr := VerifyDSSE(&bundle.DSSE, trustRoot.Signers)
		if dErr != nil {
			out.Violations = append(out.Violations, fmt.Sprintf("lock2: %v", dErr))
		} else if uErr := json.Unmarshal(payloadBytes, &stmt); uErr != nil {
			out.Violations = append(out.Violations, fmt.Sprintf("lock2: invalid in-toto statement JSON: %v", uErr))
		} else if stmt.Type != InTotoStatementTypeV1 {
			out.Violations = append(out.Violations, fmt.Sprintf("lock2: unexpected statement _type %q", stmt.Type))
		} else if stmt.PredicateType != PalomarPredicateTypeV1 {
			out.Violations = append(out.Violations, fmt.Sprintf("lock2: unexpected predicateType %q", stmt.PredicateType))
		} else {
			dsseOK = true
			predCopy := stmt.Predicate
			out.Predicate = &predCopy
			if policy.RequireHostPathsClean && !stmt.Predicate.HostPathsClean {
				lock6 = false
				out.Violations = append(out.Violations, "lock6: predicate.host_paths_clean is false")
			}
			if reHostPathLeak.Match(payloadBytes) || reUnixHomeLeak.Match(payloadBytes) {
				lock6 = false
				out.Violations = append(out.Violations, "lock6: decoded in-toto payload contains host path leak")
			}
		}
	}
	out.Locks.Lock2DSSEOK = dsseOK
	out.Locks.Lock6HygieneOK = lock6

	// Lock 3: RFC 6962 0x00/0x01 Merkle inclusion verification over canonical DSSE envelope bytes.
	dsseCanon, cErr := json.Marshal(bundle.DSSE)
	if cErr != nil {
		out.Violations = append(out.Violations, fmt.Sprintf("lock3: marshal DSSE envelope: %v", cErr))
	} else if mErr := VerifyRFC6962Inclusion(dsseCanon, &bundle.Transparency); mErr != nil {
		out.Violations = append(out.Violations, fmt.Sprintf("lock3: %v", mErr))
	} else {
		out.Locks.Lock3MerkleOK = true
	}

	// Lock 4: Distinct-witness BFT quorum (n >= 3f + 1, t >= n - f) & monotonic anti-rollback.
	if trustRoot == nil {
		out.Violations = append(out.Violations, "lock4: missing witness trust root")
	} else {
		validWits, wErr := VerifyWitnessCheckpoint(&bundle.Checkpoint, trustRoot, policy.PinnedTreeSize, bundle.Transparency.RootHash)
		out.DistinctWitnessesValid = validWits
		if wErr != nil {
			out.Violations = append(out.Violations, fmt.Sprintf("lock4: %v", wErr))
		} else if bundle.Checkpoint.TreeSize != bundle.Transparency.TreeSize {
			out.Violations = append(out.Violations, fmt.Sprintf("lock4: checkpoint tree_size=%d != transparency tree_size=%d", bundle.Checkpoint.TreeSize, bundle.Transparency.TreeSize))
		} else {
			out.Locks.Lock4QuorumOK = true
		}
	}

	// Lock 1: Live on-disk subject SHA-256 verification.
	if !dsseOK {
		out.Violations = append(out.Violations, "lock1: cannot verify subjects without authenticated in-toto statement")
	} else if len(stmt.Subject) == 0 {
		out.Violations = append(out.Violations, "lock1: in-toto statement has zero subjects")
	} else {
		subjOK := true
		verifiedCount := 0
		for _, sub := range stmt.Subject {
			wantHex := strings.TrimSpace(sub.Digest["sha256"])
			if len(wantHex) != 64 {
				subjOK = false
				out.Violations = append(out.Violations, fmt.Sprintf("lock1: subject %q missing 64-hex sha256 digest", sub.Name))
				continue
			}
			cleanRel := filepath.ToSlash(filepath.Clean(filepath.FromSlash(strings.TrimSpace(sub.Name))))
			if cleanRel == "" || cleanRel == "." || strings.HasPrefix(cleanRel, "../") || cleanRel == ".." || filepath.IsAbs(sub.Name) {
				subjOK = false
				out.Violations = append(out.Violations, fmt.Sprintf("lock1: invalid subject path %q", sub.Name))
				continue
			}
			if policy.RequireSubjectFilesOnDisk {
				if strings.TrimSpace(repoPath) == "" {
					subjOK = false
					out.Violations = append(out.Violations, "lock1: repo path required for on-disk subject digest verification")
					continue
				}
				actualHex, rErr := sha256FileHex(filepath.Join(repoPath, filepath.FromSlash(cleanRel)))
				if rErr != nil {
					subjOK = false
					out.Violations = append(out.Violations, fmt.Sprintf("lock1: subject file unreadable (%s): %v", cleanRel, rErr))
					continue
				}
				if !strings.EqualFold(actualHex, wantHex) {
					subjOK = false
					out.Violations = append(out.Violations, fmt.Sprintf("lock1: subject %s SHA-256 mismatch: expected=%s actual=%s", cleanRel, wantHex, actualHex))
					continue
				}
			}
			verifiedCount++
		}
		out.SubjectsVerified = verifiedCount
		out.Locks.Lock1SubjectsOK = subjOK && verifiedCount == len(stmt.Subject)
	}

	// Lock 5: Formal Verification Policy checks.
	if !dsseOK {
		out.Violations = append(out.Violations, "lock5: cannot evaluate formal policy without authenticated predicate")
	} else {
		p := stmt.Predicate
		polOK := true
		if p.Verdict != "PASS" {
			polOK = false
			out.Violations = append(out.Violations, fmt.Sprintf("lock5: predicate verdict is %q (expected PASS)", p.Verdict))
		}
		if len(p.KernelsPassed) < policy.MinKernels {
			polOK = false
			out.Violations = append(out.Violations, fmt.Sprintf("lock5: kernels_passed=%d < min_kernels=%d", len(p.KernelsPassed), policy.MinKernels))
		}
		if policy.RequirePalomar8 && !p.Palomar8Passed {
			polOK = false
			out.Violations = append(out.Violations, "lock5: policy requires palomar8_passed=true")
		}
		if policy.RequireZeroSmuggled && p.K6Smuggled > 0 {
			polOK = false
			out.Violations = append(out.Violations, fmt.Sprintf("lock5: k6_smuggled=%d > 0", p.K6Smuggled))
		}
		if policy.RequireK7Passed && p.K7Outcome != "passed" {
			polOK = false
			out.Violations = append(out.Violations, fmt.Sprintf("lock5: k7_outcome=%q != passed", p.K7Outcome))
		}
		if policy.RequireK8Clean && (p.K8Status != "PASS_REFUTO_CLEAN" || p.K8RefutedCount > 0) {
			polOK = false
			out.Violations = append(out.Violations, fmt.Sprintf("lock5: k8_status=%q refuted=%d", p.K8Status, p.K8RefutedCount))
		}
		if policy.MaxTcbPct > 0 && p.TcbPct > policy.MaxTcbPct {
			polOK = false
			out.Violations = append(out.Violations, fmt.Sprintf("lock5: tcb_pct=%.2f exceeds max_tcb_pct=%.2f", p.TcbPct, policy.MaxTcbPct))
		}
		if len(policy.AllowedAxioms) > 0 {
			allowed := make(map[string]bool, len(policy.AllowedAxioms))
			for _, a := range policy.AllowedAxioms {
				allowed[strings.TrimSpace(a)] = true
			}
			for _, obs := range p.AxiomsObserved {
				if !allowed[obs] {
					polOK = false
					out.Violations = append(out.Violations, fmt.Sprintf("lock5: observed axiom %q not in policy allowed_axioms", obs))
				}
			}
		}
		out.Locks.Lock5PolicyOK = polOK
	}

	out.Violations = DedupStrings(out.Violations)
	allSix := out.Locks.Lock1SubjectsOK &&
		out.Locks.Lock2DSSEOK &&
		out.Locks.Lock3MerkleOK &&
		out.Locks.Lock4QuorumOK &&
		out.Locks.Lock5PolicyOK &&
		out.Locks.Lock6HygieneOK &&
		len(out.Violations) == 0

	out.Admitted = allSix
	out.OK = allSix
	if allSix {
		out.Verdict = "ADMIT"
	} else {
		out.Verdict = "DENY"
	}
	return out
}

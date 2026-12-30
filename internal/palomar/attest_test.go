package palomar

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"math/big"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestBigNatJSONUnmarshalAndSMTOver2Pow64(t *testing.T) {
	// Curve25519 prime 2^255 - 19 and uint64 overflow 2^64 (wireguard-codecert regression).
	raw := `{"kind":"lt","args":[{"kind":"var","name":"x"},{"kind":"const","name":"18446744073709551616","nat_val":18446744073709551616}]}`
	var expr RefutoExpr
	if err := json.Unmarshal([]byte(raw), &expr); err != nil {
		t.Fatalf("BigNat failed to unmarshal 2^64: %v", err)
	}
	if len(expr.Args) != 2 || !expr.Args[1].NatVal.isValid() {
		t.Fatalf("expected valid BigNat in expr.Args[1], got %+v", expr.Args)
	}
	want, _ := new(big.Int).SetString("18446744073709551616", 10)
	if expr.Args[1].NatVal.Int.Cmp(want) != 0 {
		t.Fatalf("got %s want %s", expr.Args[1].NatVal.String(), want.String())
	}
	smt, st, ok := exprToSMTLIB2(&expr, map[string]smtSort{"x": smtSortInt})
	if !ok || st != smtSortBool || smt != "(< v_x 18446744073709551616)" {
		t.Fatalf("unexpected SMT-LIB2 for 2^64: ok=%t sort=%d smt=%q", ok, st, smt)
	}

	// 2^255 - 19 round-trip
	p25519 := "57896044618658097711785492504343953926634992332820282019728792003956564819949"
	raw2 := `{"kind":"const","name":"p25519","nat_val":` + p25519 + `}`
	var e2 RefutoExpr
	if err := json.Unmarshal([]byte(raw2), &e2); err != nil {
		t.Fatalf("BigNat failed on 2^255-19: %v", err)
	}
	if e2.NatVal.String() != p25519 {
		t.Fatalf("BigNat 2^255-19 mismatch: got %q", e2.NatVal.String())
	}
}

func TestUnreferencedFinBoolAdvisoryVsTheoremLinkedVacuity(t *testing.T) {
	// 1. Concrete Fin 3 -> Bool constant fixture never referenced in any theorem => advisory only.
	finFixture := k8SpecPayload{
		Name:    "OpenRaft.Spec.m02AllTrue3",
		Module:  "OpenRaft.Spec.JointQuorumModel",
		RetSort: "Bool",
		Binders: []k8BinderPayload{{Name: "i", Sort: "Fin"}},
		Body:    &RefutoExpr{Kind: "bool_lit", BoolVal: boolPtr(true)},
	}
	repClean := AuditReport{KernelsPassed: []string{}}
	evaluateKernel8Refuto(t.Context(), Z3ModeOff, []k8SpecPayload{finFixture}, nil, true, true, &repClean)
	if repClean.Kernel8Refuto == nil || repClean.Kernel8Refuto.Status != "PASS_REFUTO_CLEAN" || repClean.Kernel8Refuto.RefutedCount != 0 {
		t.Fatalf("expected unreferenced Fin->Bool fixture to be advisory only, got %+v", repClean.Kernel8Refuto)
	}
	if len(repClean.Kernel8Refuto.Advisories) != 1 || repClean.Kernel8Refuto.Advisories[0].Kind != "UNREFERENCED_CONCRETE_BOOL_DATA" {
		t.Fatalf("expected UNREFERENCED_CONCRETE_BOOL_DATA advisory, got %+v", repClean.Kernel8Refuto.Advisories)
	}

	// 2. Same Fin->Bool IF referenced in a theorem => MUST fail closed!
	thmUsingFin := k8TheoremPayload{
		Name:     "OpenRaft.Proofs.uses_fin_pred",
		Module:   "OpenRaft.Proofs",
		PredUses: []k8PredUsePayload{{Pred: "OpenRaft.Spec.m02AllTrue3", Polarity: "pos"}},
	}
	repUsed := AuditReport{KernelsPassed: []string{}}
	evaluateKernel8Refuto(t.Context(), Z3ModeOff, []k8SpecPayload{finFixture}, []k8TheoremPayload{thmUsingFin}, true, true, &repUsed)
	if repUsed.Kernel8Refuto == nil || repUsed.Kernel8Refuto.Status != "FAIL_REFUTO_VACUOUS" {
		t.Fatalf("theorem-referenced Fin->Bool constant MUST fail closed, got %+v", repUsed.Kernel8Refuto)
	}

	// 3. Non-Fin constant Bool (Nat, Bool) => MUST fail closed even if unreferenced!
	natBool := k8SpecPayload{
		Name:    "Automerge.Spec.buggyBloomContainsAlwaysTrue",
		Module:  "Automerge.Spec",
		RetSort: "Bool",
		Binders: []k8BinderPayload{{Name: "n", Sort: "Nat"}, {Name: "miss", Sort: "Bool"}},
		Body:    &RefutoExpr{Kind: "bool_lit", BoolVal: boolPtr(true)},
	}
	repNat := AuditReport{KernelsPassed: []string{}}
	evaluateKernel8Refuto(t.Context(), Z3ModeOff, []k8SpecPayload{natBool}, nil, true, true, &repNat)
	if repNat.Kernel8Refuto == nil || repNat.Kernel8Refuto.Status != "FAIL_REFUTO_VACUOUS" {
		t.Fatalf("non-Fin constant Bool MUST fail closed, got %+v", repNat.Kernel8Refuto)
	}
}

func TestAttestationEngineSixLocksAndAdversarialFaults(t *testing.T) {
	// Create a synthetic repo directory with 2 verifiable subject files.
	repoDir := t.TempDir()
	shaPath := filepath.Join(repoDir, "SHA256SUMS.txt")
	compPath := filepath.Join(repoDir, "comparator.json")
	if err := os.WriteFile(shaPath, []byte("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  LICENSE\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(compPath, []byte("{\"schema_version\":\"1.0.0\"}\n"), 0o644); err != nil {
		t.Fatal(err)
	}

	// Generate signer + 4 distinct witnesses (n = 4 = 3*1 + 1, f = 1, quorum = 3).
	signerKF, err := GenerateSigningKeyPair("signer-1")
	if err != nil {
		t.Fatal(err)
	}
	signerPrivBytes, _ := hex.DecodeString(signerKF.PrivateKeyHex)
	signerPriv := ed25519.PrivateKey(signerPrivBytes)

	var witKFs []AttestationKeyFile
	var witPrivs []ed25519.PrivateKey
	for i := 0; i < 4; i++ {
		wk, err := GenerateSigningKeyPair("witness")
		if err != nil {
			t.Fatal(err)
		}
		witKFs = append(witKFs, *wk)
		pb, _ := hex.DecodeString(wk.PrivateKeyHex)
		witPrivs = append(witPrivs, ed25519.PrivateKey(pb))
	}

	// Build a clean attestation bundle directly via primitives (3-of-4 witnesses cosigning).
	subjects, _, err := collectDefaultRepoSubjects(repoDir, nil)
	if err != nil {
		t.Fatal(err)
	}
	stmt := InTotoStatementV1{
		Type:          InTotoStatementTypeV1,
		Subject:       subjects,
		PredicateType: PalomarPredicateTypeV1,
		Predicate: PalomarAttestationPredicate{
			PalomarVerifyVersion: Version,
			Repo:                 "demo-pqc",
			Verdict:              "PASS",
			TrustProfile:         "C3/A",
			Palomar8Passed:       true,
			KernelsPassed:        []string{"con-leche", "con-ron", "kernel6-trusted-closure", "kernel7-qed-leaf", "kernel8-refuto", "lean-kernel-challenge", "leanchecker-paranoid", "nanoda_bin"},
			K6Status:             "PASS_TRUSTED_CLOSURE",
			K6Smuggled:           0,
			K7Outcome:            "passed",
			K7Theorems:           42,
			K8Status:             "PASS_REFUTO_CLEAN",
			K8Z3Checks:           12,
			K8RefutedCount:       0,
			AxiomsObserved:       []string{"propext"},
			TcbPct:               2.1,
			HostPathsClean:       true,
		},
	}
	stmtBytes, _ := json.Marshal(stmt)
	dsseEnv, err := SignDSSE(DSSEPayloadTypeInToto, stmtBytes, signerPriv)
	if err != nil {
		t.Fatal(err)
	}
	dsseCanon, _ := json.Marshal(dsseEnv)
	// Build a 3-leaf RFC 6962 log so audit_path is non-empty!
	tProof, err := BuildRFC6962Proof([][]byte{[]byte("prior-leaf-0"), []byte("prior-leaf-1"), dsseCanon}, 2)
	if err != nil {
		t.Fatal(err)
	}
	if len(tProof.AuditPath) == 0 {
		t.Fatalf("expected non-empty RFC 6962 audit path for tree_size=3")
	}
	origin := "palomar-verify.org/test-log/v1"
	cp, err := SignWitnessCheckpoint(origin, tProof.TreeSize, tProof.RootHash, witPrivs[:3])
	if err != nil {
		t.Fatal(err)
	}
	tr := &WitnessTrustRoot{
		SchemaVersion:  WitnessTrustRootSchemaVersion,
		Origin:         origin,
		FByzantine:     1,
		TotalWitnesses: 4,
		MinQuorum:      3,
		Signers: []TrustedKeyEntry{
			{KeyID: signerKF.KeyID, Name: "signer-1", PublicKeyHex: signerKF.PublicKeyHex},
		},
		Witnesses: []TrustedKeyEntry{
			{KeyID: witKFs[0].KeyID, Name: "w1", PublicKeyHex: witKFs[0].PublicKeyHex},
			{KeyID: witKFs[1].KeyID, Name: "w2", PublicKeyHex: witKFs[1].PublicKeyHex},
			{KeyID: witKFs[2].KeyID, Name: "w3", PublicKeyHex: witKFs[2].PublicKeyHex},
			{KeyID: witKFs[3].KeyID, Name: "w4", PublicKeyHex: witKFs[3].PublicKeyHex},
		},
	}
	bundle := &AttestationBundle{
		SchemaVersion: AttestationBundleSchemaVersion,
		DSSE:          *dsseEnv,
		Transparency:  *tProof,
		Checkpoint:    *cp,
	}
	pol := DefaultAdmissionPolicy()
	pol.PinnedTreeSize = 3

	// 1. Clean 6/6 ADMIT.
	res := VerifyAttestationBundle(bundle, tr, pol, repoDir)
	if !res.OK || !res.Admitted || res.Verdict != "ADMIT" || res.DistinctWitnessesValid != 3 || res.SubjectsVerified != 2 {
		t.Fatalf("expected clean ADMIT, got %+v", res)
	}

	// 2. Fault A: 1-byte subject tamper on disk -> DENY (lock1_subjects_ok=false).
	origComp, _ := os.ReadFile(compPath)
	_ = os.WriteFile(compPath, []byte("{\"schema_version\":\"1.0.1\"}\n"), 0o644)
	resTamper := VerifyAttestationBundle(bundle, tr, pol, repoDir)
	_ = os.WriteFile(compPath, origComp, 0o644)
	if resTamper.Admitted || resTamper.Locks.Lock1SubjectsOK {
		t.Fatalf("1-byte subject tamper MUST DENY lock1, got %+v", resTamper)
	}

	// 3. Fault B: Sybil duplicate witness replay (witness 0 repeated 3x) -> DENY (lock4_quorum_ok=false).
	sybilBundle := *bundle
	sybilCP := *cp
	sybilCP.Cosignatures = []WitnessCosignature{cp.Cosignatures[0], cp.Cosignatures[0], cp.Cosignatures[0]}
	sybilCP.Cosignatures[1].KeyID = "spoofed-alias-2"
	sybilCP.Cosignatures[2].KeyID = "spoofed-alias-3"
	sybilBundle.Checkpoint = sybilCP
	resSybil := VerifyAttestationBundle(&sybilBundle, tr, pol, repoDir)
	if resSybil.Admitted || resSybil.Locks.Lock4QuorumOK || resSybil.DistinctWitnessesValid != 1 {
		t.Fatalf("Sybil duplicate witness replay MUST DENY lock4 with distinct=1, got %+v", resSybil)
	}

	// 4. Fault C: RFC 6962 second-preimage forgery (internal node 0x01 || L || R submitted as leaf) -> DENY (lock3).
	lHash := RFC6962LeafHash([]byte("left"))
	rHash := RFC6962LeafHash([]byte("right"))
	nodeHash := RFC6962NodeHash(lHash, rHash)
	forgedPreimage := make([]byte, 0, 65)
	forgedPreimage = append(forgedPreimage, 0x01)
	forgedPreimage = append(forgedPreimage, lHash[:]...)
	forgedPreimage = append(forgedPreimage, rHash[:]...)
	forgedProof := &TransparencyProof{
		LeafHash:  hex.EncodeToString(nodeHash[:]),
		TreeSize:  1,
		LeafIndex: 0,
		RootHash:  hex.EncodeToString(nodeHash[:]),
		AuditPath: []string{},
	}
	if err := VerifyRFC6962Inclusion(forgedPreimage, forgedProof); err == nil {
		t.Fatalf("RFC 6962 0x01 internal-node second-preimage forgery MUST be rejected")
	}
	// Also test raw SHA256(0x01||L||R) vs RFC6962LeafHash(0x01||L||R) domain separation directly.
	rawNode := sha256.Sum256(forgedPreimage)
	leafOfNode := RFC6962LeafHash(forgedPreimage)
	if rawNode == leafOfNode {
		t.Fatalf("RFC 6962 domain separation broken")
	}

	// 5. Fault D: Anti-rollback check (tree_size=3 < pinned=4) -> DENY (lock4).
	polRollback := pol
	polRollback.PinnedTreeSize = 4
	resRoll := VerifyAttestationBundle(bundle, tr, polRollback, repoDir)
	if resRoll.Admitted || resRoll.Locks.Lock4QuorumOK {
		t.Fatalf("checkpoint rollback MUST DENY lock4, got %+v", resRoll)
	}

	// 6. Fault E: Policy TCB overflow (tcb_pct > max_tcb_pct) -> DENY (lock5).
	polTight := pol
	polTight.MaxTcbPct = 1.0
	resTcb := VerifyAttestationBundle(bundle, tr, polTight, repoDir)
	if resTcb.Admitted || resTcb.Locks.Lock5PolicyOK {
		t.Fatalf("TCB overflow MUST DENY lock5, got %+v", resTcb)
	}

	// 7. Fault F: DSSE PAE injectivity (type/body boundary shift breaks signature).
	pae1 := DSSEPreAuthEncode("ab", []byte("cd"))
	pae2 := DSSEPreAuthEncode("a", []byte("bcd"))
	if string(pae1) == string(pae2) || !strings.HasPrefix(string(pae1), "DSSEv1 2 ab 2 ") {
		t.Fatalf("DSSE PAE framing must be injective: %q vs %q", string(pae1), string(pae2))
	}
}

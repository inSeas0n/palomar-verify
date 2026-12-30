package palomar

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"time"
)

// leanExportMaxArgvBytes caps each `leanexport <Mod> -- <decls...>` invocation's
// command-line length well below Windows CreateProcessW's 32,767 UTF-16 code-unit
// limit (>10 KiB headroom). Each bounded batch is independently exported and
// replayed across all external kernels, crediting a kernel only if it accepts
// EVERY batch.
const leanExportMaxArgvBytes = 22_000

// ChunkDeclsByArgvBudget partitions Lean declaration names into order-preserving
// batches whose serialized argv footprint stays within maxBytes.
func ChunkDeclsByArgvBudget(decls []string, maxBytes int) [][]string {
	if len(decls) == 0 {
		return nil
	}
	if maxBytes <= 0 {
		maxBytes = leanExportMaxArgvBytes
	}
	total := 0
	for _, d := range decls {
		total += len(d) + 1
	}
	if total <= maxBytes {
		return [][]string{decls}
	}
	var chunks [][]string
	start := 0
	cur := 0
	for i, d := range decls {
		cost := len(d) + 1
		if i > start && cur+cost > maxBytes {
			chunks = append(chunks, decls[start:i])
			start = i
			cur = 0
		}
		cur += cost
	}
	if start < len(decls) {
		chunks = append(chunks, decls[start:])
	}
	return chunks
}

func leanExportDeclBudget(leanExportExe, modName string, maxArgvBytes int) int {
	if maxArgvBytes <= 0 {
		maxArgvBytes = leanExportMaxArgvBytes
	}
	prefixCost := len(leanExportExe) + 4 + len(modName) + 4
	declBudget := maxArgvBytes - prefixCost
	if declBudget < 1024 {
		declBudget = 1024
	}
	return declBudget
}

type nanodaConfig struct {
	ExportFilePath          string   `json:"export_file_path"`
	UseStdin                bool     `json:"use_stdin"`
	PermittedAxioms         []string `json:"permitted_axioms"`
	UnpermittedAxiomHardErr bool     `json:"unpermitted_axiom_hard_error"`
	NatExtension            bool     `json:"nat_extension"`
	StringExtension         bool     `json:"string_extension"`
	PrintSuccessMessage     bool     `json:"print_success_message"`
}

func leanExportStderrHasError(stderr string) bool {
	low := strings.ToLower(stderr)
	return strings.Contains(low, "panic") ||
		strings.Contains(low, "not found in environment") ||
		strings.Contains(low, "unknown constant") ||
		strings.Contains(low, "failed to read file")
}

func replayExportWithExternalKernels(
	ctx context.Context,
	explicitBinDir string,
	toolchainBinDir string,
	tmpDir string,
	ndjsonPath string,
	label string,
	allowMissing bool,
) (passed []string, skipped []string, violations []string) {
	nanodaCfgPath := filepath.Join(tmpDir, "nanoda_config.json")
	cfgBytes, _ := json.Marshal(nanodaConfig{
		ExportFilePath:          ndjsonPath,
		UseStdin:                false,
		PermittedAxioms:         []string{"propext", "Classical.choice", "Quot.sound"},
		UnpermittedAxiomHardErr: true,
		NatExtension:            true,
		StringExtension:         true,
		PrintSuccessMessage:     true,
	})
	if err := os.WriteFile(nanodaCfgPath, cfgBytes, 0o600); err != nil {
		return nil, nil, []string{fmt.Sprintf("paranoid failed writing nanoda config for %s: %v", label, err)}
	}

	type kernelSpec struct {
		name string
		tool string
		args []string
	}
	kernels := []kernelSpec{
		{
			name: "leanchecker-paranoid",
			tool: "leanchecker-paranoid",
			args: []string{"--from-export", ndjsonPath},
		},
		{
			name: "nanoda_bin",
			tool: "nanoda_bin",
			args: []string{nanodaCfgPath},
		},
		{
			name: "con-leche",
			tool: "con-leche",
			args: []string{ndjsonPath},
		},
		{
			name: "con-ron",
			tool: "con-ron",
			args: []string{ndjsonPath},
		},
	}

	type kernelResult struct {
		name string
		ok   bool
		skip string
		viol string
	}
	results := make([]kernelResult, len(kernels))
	var wg sync.WaitGroup
	for idx, k := range kernels {
		wg.Add(1)
		go func(i int, ks kernelSpec) {
			defer wg.Done()
			exePath, ok := ResolveKernelBin(explicitBinDir, toolchainBinDir, ks.tool)
			if !ok {
				if allowMissing {
					results[i] = kernelResult{
						name: ks.name,
						ok:   false,
						skip: ks.name + ":missing_binary_allowed",
					}
					return
				}
				results[i] = kernelResult{
					name: ks.name,
					ok:   false,
					viol: fmt.Sprintf("paranoid kernel binary missing (%s); set PALOMAR_KERNEL_BIN_DIR or install in Lean toolchain bin/PATH", ks.name),
				}
				return
			}
			var exportBytes int64
			if fi, stErr := os.Stat(ndjsonPath); stErr == nil {
				exportBytes = fi.Size()
			}
			extraEnv := MimallocEnv(mimallocCollectFromCtx(ctx))
			outStr, errStr, err := runBoundedCmd(ctx, 90*time.Second, tmpDir, extraEnv, exePath, ks.args...)
			if err != nil {
				detail := clipSnippet(errStr, 200)
				if detail == "" {
					detail = clipSnippet(outStr, 200)
				}
				code := ExtractExitCode(err)
				verdict := ClassifyKernelExecution(code, err, errStr, exportBytes, DefaultMaxExportBytes)
				msg := fmt.Sprintf("paranoid kernel %s rejected %s: %v (%s)", ks.name, label, err, detail)
				if verdict != KernelVerdictReject {
					msg = fmt.Sprintf("paranoid kernel %s %s on %s (exit=%d): %s", ks.name, verdict, label, code, detail)
				}
				results[i] = kernelResult{
					name: ks.name,
					ok:   false,
					viol: msg,
				}
				return
			}
			results[i] = kernelResult{name: ks.name, ok: true}
		}(idx, k)
	}
	wg.Wait()

	for _, r := range results {
		if r.ok {
			passed = append(passed, r.name)
		} else if r.skip != "" {
			skipped = append(skipped, r.skip)
		} else if r.viol != "" {
			violations = append(violations, r.viol)
		}
	}
	return passed, skipped, violations
}

func probeLean4LeanKernel(
	ctx context.Context,
	explicitBinDir string,
	toolchainBinDir string,
	workDir string,
	leanPath string,
	modName string,
	label string,
) (passed string, skipped string, violation string) {
	l4lExe, ok := ResolveKernelBin(explicitBinDir, toolchainBinDir, "lean4lean")
	if !ok {
		return "", "", ""
	}
	tcVer := leanToolchainVersionTag(filepath.Dir(toolchainBinDir))
	outStr, errStr, err := runBoundedCmd(ctx, 45*time.Second, workDir, []string{"LEAN_PATH=" + leanPath}, l4lExe, modName)
	if err == nil {
		return "lean4lean", "", ""
	}
	combinedLow := strings.ToLower(errStr + "\n" + outStr)
	if strings.Contains(combinedLow, "incompatible header") {
		return "", "lean4lean:incompatible_olean_header_" + tcVer, ""
	}
	detail := clipSnippet(errStr, 200)
	if detail == "" {
		detail = clipSnippet(outStr, 200)
	}
	return "", "", fmt.Sprintf("paranoid kernel lean4lean rejected %s: %v (%s)", label, err, detail)
}

func exportAndReplayWithExternalKernels(
	ctx context.Context,
	explicitBinDir string,
	toolchainBinDir string,
	workDir string,
	tmpDir string,
	leanPath string,
	modName string,
	decls []string,
	label string,
	failPrefix string,
	allowMissing bool,
) (passed []string, skipped []string, violations []string, exportFailed bool) {
	leanExportExe, ok := ResolveKernelBin(explicitBinDir, toolchainBinDir, "leanexport")
	if !ok {
		if allowMissing {
			return nil, []string{"external-ndjson-kernels:leanexport_missing_allowed"}, nil, false
		}
		return nil, nil, []string{
			fmt.Sprintf("%s: leanexport binary missing; set PALOMAR_KERNEL_BIN_DIR or install in Lean toolchain bin/PATH", failPrefix),
		}, true
	}
	declBudget := leanExportDeclBudget(leanExportExe, modName, leanExportMaxArgvBytes)
	chunks := ChunkDeclsByArgvBudget(decls, declBudget)
	if len(chunks) == 0 {
		return nil, nil, nil, false
	}

	modBase := sanitizeLeanModuleName(modName)
	multiChunk := len(chunks) > 1
	kernelPassCounts := make(map[string]int, 4)
	var kernelOrder []string

	for idx, chunk := range chunks {
		ndjsonName := modBase + ".ndjson"
		chunkLabel := label
		if multiChunk {
			ndjsonName = fmt.Sprintf("%s_chunk%03d.ndjson", modBase, idx+1)
			chunkLabel = fmt.Sprintf("%s [chunk %d/%d]", label, idx+1, len(chunks))
		}
		ndjsonPath := filepath.Join(tmpDir, ndjsonName)
		expFile, err := os.Create(ndjsonPath)
		if err != nil {
			return nil, DedupStrings(skipped), append(violations, fmt.Sprintf("paranoid export create error for %s: %v", chunkLabel, err)), true
		}

		expArgs := make([]string, 0, 2+len(chunk))
		expArgs = append(expArgs, modName, "--")
		expArgs = append(expArgs, chunk...)

		cctx, cancel := context.WithTimeout(ctx, 90*time.Second)
		expCmd := exec.CommandContext(cctx, leanExportExe, expArgs...)
		expCmd.Dir = workDir
		expCmd.Env = append(os.Environ(), "LEAN_PATH="+leanPath, "ELAN_NO_UPDATE=1", "CUDA_VISIBLE_DEVICES=-1")
		expCmd.Stdin = strings.NewReader("")
		expCmd.Stdout = expFile
		var expErrBuf bytes.Buffer
		expCmd.Stderr = &expErrBuf
		expErr := expCmd.Run()
		cancel()
		_ = expFile.Close()

		expStderr := expErrBuf.String()
		fi, statErr := os.Stat(ndjsonPath)
		var size int64
		if fi != nil {
			size = fi.Size()
		}
		if expErr != nil || leanExportStderrHasError(expStderr) || statErr != nil || size < 64 {
			_ = os.Remove(ndjsonPath)
			chunkSuffix := ""
			if multiChunk {
				chunkSuffix = fmt.Sprintf(" [chunk %d/%d]", idx+1, len(chunks))
			}
			return nil, DedupStrings(skipped), append(violations, fmt.Sprintf(
				"%s%s: err=%v stderr=%s size=%d",
				failPrefix, chunkSuffix, expErr, clipSnippet(expStderr, 200), size,
			)), true
		}

		kp, ks, kv := replayExportWithExternalKernels(ctx, explicitBinDir, toolchainBinDir, tmpDir, ndjsonPath, chunkLabel, allowMissing)
		if multiChunk {
			_ = os.Remove(ndjsonPath)
		}
		for _, k := range DedupStrings(kp) {
			if kernelPassCounts[k] == 0 {
				kernelOrder = append(kernelOrder, k)
			}
			kernelPassCounts[k]++
		}
		skipped = append(skipped, ks...)
		violations = append(violations, kv...)
	}

	// Credit a kernel only if it accepted EVERY chunk (fail-closed aggregation).
	for _, k := range kernelOrder {
		if kernelPassCounts[k] == len(chunks) {
			passed = append(passed, k)
		}
	}
	return passed, DedupStrings(skipped), violations, false
}

func hasAnyOlean(dir string) bool {
	found := false
	_ = filepath.WalkDir(dir, func(p string, d os.DirEntry, err error) error {
		if err != nil || found {
			return nil
		}
		if !d.IsDir() && strings.EqualFold(filepath.Ext(d.Name()), ".olean") {
			found = true
			return filepath.SkipAll
		}
		return nil
	})
	return found
}

func verifyStandaloneLeanParanoid(
	ctx context.Context,
	prefix string,
	explicitBinDir string,
	mode string,
	allowMissing bool,
	absPath string,
	relSlash string,
) (theorems int, passed []string, skipped []string, violations []string) {
	raw, err := os.ReadFile(absPath)
	if err != nil {
		return 0, nil, nil, []string{fmt.Sprintf("paranoid unreadable lean file %s: %v", relSlash, err)}
	}
	clean := StripLeanSource(string(raw))
	decls := ExtractQualifiedLeanTheorems(clean)
	if len(decls) == 0 {
		return 0, nil, nil, nil
	}

	tmpDir, err := os.MkdirTemp("", "palomar-standalone-*")
	if err != nil {
		return 0, nil, nil, []string{fmt.Sprintf("paranoid tempdir error for %s: %v", relSlash, err)}
	}
	defer os.RemoveAll(tmpDir)

	stem := strings.TrimSuffix(filepath.Base(absPath), filepath.Ext(absPath))
	modName := sanitizeLeanModuleName(stem)
	srcCopy := filepath.Join(tmpDir, modName+".lean")
	if err := os.WriteFile(srcCopy, raw, 0o600); err != nil {
		return 0, nil, nil, []string{fmt.Sprintf("paranoid copy error for %s: %v", relSlash, err)}
	}

	binDir := filepath.Join(prefix, "bin")
	libDir := filepath.Join(prefix, "lib", "lean")
	leanExe := filepath.Join(binDir, leanExeName("lean"))
	oleanPath := filepath.Join(tmpDir, modName+".olean")

	outCompile, errCompile, compErr := runBoundedCmd(ctx, 120*time.Second, tmpDir, nil, leanExe, "-R", tmpDir, "-o", oleanPath, srcCopy)
	if compErr != nil {
		detail := clipSnippet(errCompile, 220)
		if detail == "" {
			detail = clipSnippet(outCompile, 220)
		}
		return len(decls), nil, nil, []string{fmt.Sprintf("paranoid lean compile failed on %s: %v (%s)", relSlash, compErr, detail)}
	}
	if strings.Contains(outCompile, "declaration uses 'sorry'") || strings.Contains(errCompile, "declaration uses 'sorry'") {
		return len(decls), nil, nil, []string{fmt.Sprintf("paranoid lean compile detected sorry on %s", relSlash)}
	}
	passed = append(passed, "lean-kernel-standalone")

	if mode == ModeLeanK167 {
		skipped = append(skipped, "external-ndjson-kernels:skipped_in_lean-k167_mode")
		return len(decls), passed, skipped, violations
	}

	leanPath := tmpDir + string(os.PathListSeparator) + libDir
	p, s, v, expFailed := exportAndReplayWithExternalKernels(
		ctx, explicitBinDir, binDir, tmpDir, tmpDir, leanPath, modName, decls, relSlash,
		fmt.Sprintf("paranoid leanexport failed on %s", relSlash), allowMissing,
	)
	if expFailed {
		return len(decls), passed, append(skipped, s...), append(violations, v...)
	}
	if lp, ls, lv := probeLean4LeanKernel(ctx, explicitBinDir, binDir, tmpDir, leanPath, modName, relSlash); lp != "" {
		p = append(p, lp)
	} else if ls != "" {
		s = append(s, ls)
	} else if lv != "" {
		v = append(v, lv)
	}
	return len(decls), append(passed, p...), append(skipped, s...), append(violations, v...)
}

func verifyLakeProjectParanoid(
	ctx context.Context,
	repoPath string,
	lakeDir string,
	explicitBinDir string,
	mode string,
	allowMissing bool,
) (toolchainTag string, checkedFiles int, theorems int, passed []string, skipped []string, violations []string) {
	relLake, _ := filepath.Rel(repoPath, lakeDir)
	relLakeSlash := filepath.ToSlash(relLake)
	if relLakeSlash == "." {
		relLakeSlash = filepath.Base(repoPath)
	}

	tcSpec := ""
	if rawTC, err := os.ReadFile(filepath.Join(lakeDir, "lean-toolchain")); err == nil {
		tcSpec = strings.TrimSpace(string(rawTC))
	}
	prefix, err := ResolveLeanToolchainPrefix(tcSpec)
	if err != nil {
		return "", 0, 0, nil, nil, []string{fmt.Sprintf("paranoid toolchain resolution failed for %s: %v", relLakeSlash, err)}
	}
	toolchainTag = leanToolchainVersionTag(prefix)

	buildLib := filepath.Join(lakeDir, ".lake", "build", "lib", "lean")
	if !hasAnyOlean(buildLib) {
		buildLibAlt := filepath.Join(lakeDir, ".lake", "build", "lib")
		if !hasAnyOlean(buildLibAlt) {
			return toolchainTag, 0, 0, nil, nil, []string{fmt.Sprintf("paranoid lake project %s has no compiled .olean artifacts under .lake/build/lib (run lake build first)", relLakeSlash)}
		}
		buildLib = buildLibAlt
	}

	lakefileText := ""
	for _, lf := range []string{"lakefile.toml", "lakefile.lean"} {
		if raw, rErr := os.ReadFile(filepath.Join(lakeDir, lf)); rErr == nil {
			lakefileText += string(raw) + "\n"
		}
	}
	usesMathlib := strings.Contains(strings.ToLower(lakefileText), "mathlib")
	leanPath := buildLakeLeanPath(lakeDir, prefix)
	binDir := filepath.Join(prefix, "bin")
	leanExe := filepath.Join(binDir, leanExeName("lean"))

	// Check Challenge.lean / CertAxioms.lean / Axioms.lean read-only directly with lean (NO -o write).
	var entryFile string
	var entryKernelName string
	for _, cand := range []struct {
		name  string
		label string
	}{
		{"Challenge.lean", "lean-kernel-challenge"},
		{"CertAxioms.lean", "lean-kernel-axioms"},
		{"Axioms.lean", "lean-kernel-axioms"},
	} {
		p := filepath.Join(lakeDir, cand.name)
		if _, stErr := os.Stat(p); stErr == nil {
			entryFile = p
			entryKernelName = cand.label
			break
		}
	}

	if entryFile != "" {
		outStr, errStr, runErr := runBoundedCmd(ctx, 120*time.Second, lakeDir, []string{"LEAN_PATH=" + leanPath}, leanExe, entryFile)
		if runErr != nil {
			detail := clipSnippet(errStr, 220)
			if detail == "" {
				detail = clipSnippet(outStr, 220)
			}
			violations = append(violations, fmt.Sprintf("paranoid %s failed on %s/%s: %v (%s)", entryKernelName, relLakeSlash, filepath.Base(entryFile), runErr, detail))
		} else {
			if strings.Contains(outStr, "sorryAx") ||
				strings.Contains(outStr, "Lean.ofReduceBool") ||
				strings.Contains(outStr, "Lean.trustCompiler") ||
				strings.Contains(outStr, "declaration uses 'sorry'") ||
				strings.Contains(errStr, "declaration uses 'sorry'") {
				violations = append(violations, fmt.Sprintf("paranoid forbidden axiom detected in %s/%s output", relLakeSlash, filepath.Base(entryFile)))
			} else {
				passed = append(passed, entryKernelName)
				checkedFiles++
			}
		}
	}

	if mode == ModeLeanK167 {
		skipped = append(skipped, "external-ndjson-kernels:skipped_in_lean-k167_mode")
		return toolchainTag, checkedFiles, theorems, passed, skipped, violations
	}

	if usesMathlib {
		skipped = append(skipped, "ndjson-replay:mathlib_closure_skipped")
		if entryFile == "" {
			violations = append(violations, fmt.Sprintf("paranoid mathlib lake project %s missing Challenge.lean or Axioms.lean entry for read-only kernel check", relLakeSlash))
		}
		return toolchainTag, checkedFiles, theorems, passed, skipped, violations
	}

	var exportMod string
	var exportDecls []string
	if entryFile != "" {
		if raw, rErr := os.ReadFile(entryFile); rErr == nil {
			clean := StripLeanSource(string(raw))
			for _, m := range reLeanPrintAxioms.FindAllStringSubmatch(clean, -1) {
				if len(m) == 2 {
					exportDecls = append(exportDecls, strings.TrimSpace(m[1]))
				}
			}
			entryStem := strings.TrimSuffix(filepath.Base(entryFile), filepath.Ext(entryFile))
			if _, stErr := os.Stat(filepath.Join(buildLib, entryStem+".olean")); stErr == nil {
				exportMod = entryStem
			}
			if exportMod == "" {
				for _, ln := range strings.Split(strings.ReplaceAll(clean, "\r\n", "\n"), "\n") {
					t := strings.TrimSpace(ln)
					if strings.HasPrefix(t, "import ") {
						exportMod = strings.TrimSpace(strings.TrimPrefix(t, "import "))
						break
					}
				}
			}
			if len(exportDecls) == 0 && exportMod == entryStem {
				exportDecls = ExtractQualifiedLeanTheorems(clean)
			}
		}
	}
	exportDecls = DedupStrings(exportDecls)
	if entryFile != "" && len(exportDecls) == 0 && len(violations) == 0 {
		violations = append(violations, fmt.Sprintf("paranoid pure-Init lake project %s/%s has 0 #print axioms declarations for leanexport external-kernel replay", relLakeSlash, filepath.Base(entryFile)))
		return toolchainTag, checkedFiles, theorems, passed, skipped, violations
	}
	if exportMod != "" && len(exportDecls) > 0 {
		tmpDir, mkErr := os.MkdirTemp("", "palomar-lake-*")
		if mkErr != nil {
			violations = append(violations, fmt.Sprintf("paranoid tempdir error for %s: %v", relLakeSlash, mkErr))
			return toolchainTag, checkedFiles, theorems, passed, skipped, violations
		}
		defer os.RemoveAll(tmpDir)

		kp, ks, kv, expFailed := exportAndReplayWithExternalKernels(
			ctx, explicitBinDir, binDir, lakeDir, tmpDir, leanPath, exportMod, exportDecls, relLakeSlash+"/"+exportMod,
			fmt.Sprintf("paranoid lake leanexport failed on %s (%s)", relLakeSlash, exportMod), allowMissing,
		)
		if expFailed {
			skipped = append(skipped, ks...)
			violations = append(violations, kv...)
			return toolchainTag, checkedFiles, theorems, passed, skipped, violations
		}
		if lp, ls, lv := probeLean4LeanKernel(ctx, explicitBinDir, binDir, lakeDir, leanPath, exportMod, relLakeSlash+"/"+exportMod); lp != "" {
			kp = append(kp, lp)
		} else if ls != "" {
			ks = append(ks, ls)
		} else if lv != "" {
			kv = append(kv, lv)
		}
		theorems += len(exportDecls)
		passed = append(passed, kp...)
		skipped = append(skipped, ks...)
		violations = append(violations, kv...)
	}

	return toolchainTag, checkedFiles, theorems, passed, skipped, violations
}

func discoverLakeAndLeanFiles(repoPath string) (lakeDirs []string, posLeanFiles []string) {
	_ = filepath.WalkDir(repoPath, func(p string, d os.DirEntry, err error) error {
		if err != nil {
			return nil
		}
		if d.IsDir() {
			if shouldSkipAuditDir(d.Name()) || strings.EqualFold(d.Name(), "neg") {
				return filepath.SkipDir
			}
			for _, lf := range []string{"lakefile.toml", "lakefile.lean"} {
				if _, stErr := os.Stat(filepath.Join(p, lf)); stErr == nil {
					lakeDirs = append(lakeDirs, p)
					break
				}
			}
			return nil
		}
		if strings.EqualFold(filepath.Ext(d.Name()), ".lean") && !IsNegativeLeanFile(d.Name()) {
			posLeanFiles = append(posLeanFiles, p)
		}
		return nil
	})
	slices.Sort(lakeDirs)
	slices.Sort(posLeanFiles)
	return lakeDirs, posLeanFiles
}

func runParanoidKernels(ctx context.Context, opts AuditOptions, rep *AuditReport) []string {
	ctx = withMimallocCollect(ctx, opts.MimallocGenericCollect)
	lakeDirs, posLeanFiles := discoverLakeAndLeanFiles(opts.RepoPath)
	if rep.LeanPosFiles == 0 {
		return lakeDirs
	}

	isInsideAnyLake := func(p string) bool {
		cleanP := strings.ToLower(filepath.Clean(p))
		for _, ld := range lakeDirs {
			cleanLD := strings.ToLower(filepath.Clean(ld)) + string(filepath.Separator)
			if strings.HasPrefix(cleanP, cleanLD) {
				return true
			}
		}
		return false
	}

	var standaloneFiles []string
	for _, p := range posLeanFiles {
		if !isInsideAnyLake(p) {
			standaloneFiles = append(standaloneFiles, p)
		}
	}

	var kernelsPassed []string
	var kernelsSkipped []string

	if len(standaloneFiles) > 0 {
		prefix, err := ResolveLeanToolchainPrefix("")
		if err != nil {
			rep.Violations = append(rep.Violations, fmt.Sprintf("paranoid toolchain error: %v", err))
		} else {
			if rep.LeanToolchain == "" {
				rep.LeanToolchain = leanToolchainVersionTag(prefix)
			}
			for _, fpath := range standaloneFiles {
				rel, _ := filepath.Rel(opts.RepoPath, fpath)
				relSlash := filepath.ToSlash(rel)
				thms, kp, ks, kv := verifyStandaloneLeanParanoid(ctx, prefix, opts.KernelBinDir, opts.Mode, opts.AllowMissingExternalKernels, fpath, relSlash)
				if thms > 0 {
					rep.ParanoidCheckedFiles++
					rep.ParanoidTheoremsChecked += thms
				}
				kernelsPassed = append(kernelsPassed, kp...)
				kernelsSkipped = append(kernelsSkipped, ks...)
				rep.Violations = append(rep.Violations, kv...)
			}
		}
	}

	for _, ld := range lakeDirs {
		tcTag, cf, thms, kp, ks, kv := verifyLakeProjectParanoid(ctx, opts.RepoPath, ld, opts.KernelBinDir, opts.Mode, opts.AllowMissingExternalKernels)
		if rep.LeanToolchain == "" && tcTag != "" {
			rep.LeanToolchain = tcTag
		}
		rep.ParanoidCheckedFiles += cf
		rep.ParanoidTheoremsChecked += thms
		kernelsPassed = append(kernelsPassed, kp...)
		kernelsSkipped = append(kernelsSkipped, ks...)
		rep.Violations = append(rep.Violations, kv...)
	}

	rep.KernelsPassed = DedupStrings(append(rep.KernelsPassed, kernelsPassed...))
	slices.Sort(rep.KernelsPassed)
	rep.KernelsSkipped = DedupStrings(append(rep.KernelsSkipped, kernelsSkipped...))
	slices.Sort(rep.KernelsSkipped)
	return lakeDirs
}

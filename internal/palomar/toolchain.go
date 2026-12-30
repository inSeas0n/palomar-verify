package palomar

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"
)

var (
	reLeanSemVerTag = regexp.MustCompile(`(?:^|---)v?(\d+)\.(\d+)\.(\d+)(?:-([A-Za-z0-9.-]+))?$`)
	reTomlPathDep   = regexp.MustCompile(`(?m)^\s*path\s*=\s*"([^"]+)"`)

	defaultLeanPrefixOnce sync.Once
	defaultLeanPrefixVal  string
	defaultLeanPrefixErr  error
)

func leanExeName(base string) string {
	if runtime.GOOS == "windows" && !strings.HasSuffix(strings.ToLower(base), ".exe") {
		return base + ".exe"
	}
	return base
}

func elanToolchainDirName(spec string) string {
	s := strings.TrimSpace(spec)
	if s == "" {
		return ""
	}
	s = strings.ReplaceAll(s, "/", "--")
	s = strings.ReplaceAll(s, ":", "---")
	return s
}

func parseLeanToolchainSemVer(dirName string) (major, minor, patch int, prerelease string, ok bool) {
	m := reLeanSemVerTag.FindStringSubmatch(strings.TrimSpace(dirName))
	if len(m) < 4 {
		return 0, 0, 0, "", false
	}
	maj, e1 := strconv.Atoi(m[1])
	min, e2 := strconv.Atoi(m[2])
	pat, e3 := strconv.Atoi(m[3])
	if e1 != nil || e2 != nil || e3 != nil {
		return 0, 0, 0, "", false
	}
	pre := ""
	if len(m) >= 5 {
		pre = m[4]
	}
	return maj, min, pat, pre, true
}

// compareLeanToolchainNames orders elan toolchain directories by SemVer with stable
// releases strictly preferred over prereleases (e.g. v4.37.0 > v4.37.0-rc2 > v4.36.0).
func compareLeanToolchainNames(a, b string) int {
	aMaj, aMin, aPat, aPre, aOK := parseLeanToolchainSemVer(a)
	bMaj, bMin, bPat, bPre, bOK := parseLeanToolchainSemVer(b)
	if aOK && bOK {
		if aMaj != bMaj {
			if aMaj < bMaj {
				return -1
			}
			return 1
		}
		if aMin != bMin {
			if aMin < bMin {
				return -1
			}
			return 1
		}
		if aPat != bPat {
			if aPat < bPat {
				return -1
			}
			return 1
		}
		if aPre != bPre {
			if aPre == "" {
				return 1
			}
			if bPre == "" {
				return -1
			}
			return strings.Compare(aPre, bPre)
		}
	}
	return strings.Compare(a, b)
}

func leanToolchainVersionTag(prefix string) string {
	base := strings.TrimSpace(filepath.Base(filepath.Clean(prefix)))
	if idx := strings.LastIndex(base, "---"); idx >= 0 && idx+3 < len(base) {
		return base[idx+3:]
	}
	if base != "" && base != "." {
		return base
	}
	return "unknown"
}

func userHomeDir() string {
	if h, err := os.UserHomeDir(); err == nil && strings.TrimSpace(h) != "" {
		return strings.TrimSpace(h)
	}
	for _, key := range []string{"USERPROFILE", "HOME"} {
		if v := strings.TrimSpace(os.Getenv(key)); v != "" {
			return v
		}
	}
	return ""
}

// ResolveLeanToolchainPrefix locates the Lean 4 toolchain installation directory,
// preferring an exact elan match for preferredSpec before falling back to the
// newest installed elan toolchain or `lean --print-prefix` on PATH.
func ResolveLeanToolchainPrefix(preferredSpec string) (string, error) {
	home := userHomeDir()
	if home != "" && strings.TrimSpace(preferredSpec) != "" {
		cand := filepath.Join(home, ".elan", "toolchains", elanToolchainDirName(preferredSpec))
		if _, err := os.Stat(filepath.Join(cand, "bin", leanExeName("lean"))); err == nil {
			return cand, nil
		}
	}

	defaultLeanPrefixOnce.Do(func() {
		if home != "" {
			tcRoot := filepath.Join(home, ".elan", "toolchains")
			if entries, err := os.ReadDir(tcRoot); err == nil {
				var names []string
				for _, e := range entries {
					if e.IsDir() {
						if _, stErr := os.Stat(filepath.Join(tcRoot, e.Name(), "bin", leanExeName("lean"))); stErr == nil {
							names = append(names, e.Name())
						}
					}
				}
				slices.SortFunc(names, compareLeanToolchainNames)
				if len(names) > 0 {
					defaultLeanPrefixVal = filepath.Join(tcRoot, names[len(names)-1])
					return
				}
			}
		}
		ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
		defer cancel()
		cmd := exec.CommandContext(ctx, leanExeName("lean"), "--print-prefix")
		cmd.Env = append(os.Environ(), "ELAN_NO_UPDATE=1", "CUDA_VISIBLE_DEVICES=-1")
		cmd.Stdin = strings.NewReader("")
		out, err := cmd.Output()
		if err != nil {
			defaultLeanPrefixErr = fmt.Errorf("failed to resolve Lean toolchain prefix: %w", err)
			return
		}
		p := strings.TrimSpace(string(out))
		if p == "" {
			defaultLeanPrefixErr = fmt.Errorf("lean --print-prefix returned empty output")
			return
		}
		defaultLeanPrefixVal = p
	})
	return defaultLeanPrefixVal, defaultLeanPrefixErr
}

// ResolveKernelBin searches for an external verification kernel or exporter
// binary in PALOMAR_KERNEL_BIN_DIR / explicit override, then the active Lean
// toolchain bin directory, then other installed elan toolchains, and finally PATH.
func ResolveKernelBin(explicitBinDir, toolchainBinDir, toolName string) (string, bool) {
	exeName := leanExeName(toolName)
	checkDir := func(dir string) (string, bool) {
		dir = strings.TrimSpace(dir)
		if dir == "" {
			return "", false
		}
		cand := filepath.Join(dir, exeName)
		if st, err := os.Stat(cand); err == nil && !st.IsDir() {
			return cand, true
		}
		return "", false
	}

	if p, ok := checkDir(explicitBinDir); ok {
		return p, true
	}
	if p, ok := checkDir(os.Getenv("PALOMAR_KERNEL_BIN_DIR")); ok {
		return p, true
	}
	if p, ok := checkDir(toolchainBinDir); ok {
		return p, true
	}
	if p, err := exec.LookPath(exeName); err == nil && strings.TrimSpace(p) != "" {
		return p, true
	}
	if home := userHomeDir(); home != "" {
		tcRoot := filepath.Join(home, ".elan", "toolchains")
		if entries, err := os.ReadDir(tcRoot); err == nil {
			var names []string
			for _, e := range entries {
				if e.IsDir() {
					names = append(names, e.Name())
				}
			}
			slices.SortFunc(names, compareLeanToolchainNames)
			for i := len(names) - 1; i >= 0; i-- {
				if p, ok := checkDir(filepath.Join(tcRoot, names[i], "bin")); ok {
					return p, true
				}
			}
		}
	}
	return "", false
}

func buildLakeLeanPath(lakeDir string, prefix string) string {
	var parts []string
	addIfDir := func(p string) {
		if st, err := os.Stat(p); err == nil && st.IsDir() {
			if !slices.Contains(parts, p) {
				parts = append(parts, p)
			}
		}
	}
	leanLibDir := filepath.Join(lakeDir, ".lake", "build", "lib", "lean")
	if st, err := os.Stat(leanLibDir); err == nil && st.IsDir() {
		addIfDir(leanLibDir)
	} else {
		addIfDir(filepath.Join(lakeDir, ".lake", "build", "lib"))
	}
	if raw, err := os.ReadFile(filepath.Join(lakeDir, "lakefile.toml")); err == nil {
		for _, m := range reTomlPathDep.FindAllStringSubmatch(string(raw), -1) {
			if len(m) == 2 {
				depDir := filepath.Clean(filepath.Join(lakeDir, filepath.FromSlash(m[1])))
				addIfDir(filepath.Join(depDir, ".lake", "build", "lib", "lean"))
			}
		}
	}
	pkgDir := filepath.Join(lakeDir, ".lake", "packages")
	if entries, err := os.ReadDir(pkgDir); err == nil {
		var pkgNames []string
		for _, e := range entries {
			if e.IsDir() {
				pkgNames = append(pkgNames, e.Name())
			}
		}
		slices.Sort(pkgNames)
		for _, name := range pkgNames {
			addIfDir(filepath.Join(pkgDir, name, ".lake", "build", "lib", "lean"))
		}
	}
	addIfDir(filepath.Join(prefix, "lib", "lean"))
	return strings.Join(parts, string(os.PathListSeparator))
}

func sanitizeLeanModuleName(stem string) string {
	var b strings.Builder
	for i := 0; i < len(stem); i++ {
		c := stem[i]
		if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_' {
			b.WriteByte(c)
		} else {
			b.WriteByte('_')
		}
	}
	out := b.String()
	if out == "" || (out[0] >= '0' && out[0] <= '9') || out[0] == '_' {
		out = "M_" + out
	}
	return out
}

func runBoundedCmd(ctx context.Context, timeout time.Duration, cwd string, extraEnv []string, exe string, args ...string) (string, string, error) {
	cctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	cmd := exec.CommandContext(cctx, exe, args...)
	if cwd != "" {
		cmd.Dir = cwd
	}
	env := append(os.Environ(), "ELAN_NO_UPDATE=1", "CUDA_VISIBLE_DEVICES=-1")
	if len(extraEnv) > 0 {
		env = append(env, extraEnv...)
	}
	cmd.Env = env
	cmd.Stdin = strings.NewReader("")
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	return stdout.String(), stderr.String(), err
}

func clipSnippet(s string, maxLen int) string {
	s = strings.TrimSpace(strings.ReplaceAll(strings.ReplaceAll(s, "\r\n", " "), "\n", " "))
	if len(s) <= maxLen {
		return s
	}
	return s[:maxLen] + "..."
}

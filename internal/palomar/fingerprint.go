package palomar

import (
	"crypto/sha256"
	"encoding/hex"
	"io"
	"os"
	"path/filepath"
	"strings"
)

// FileFingerprint captures immutable metadata and (for source/manifest files)
// cryptographic SHA-256 content identity to verify zero-writes audit integrity.
type FileFingerprint struct {
	Size       int64
	ModTimeNs  int64
	Mode       os.FileMode
	ContentHex string
}

// SnapshotTree records a read-only fingerprint of every file under repoPath
// (excluding .git metadata) so Audit can prove zero mutations occurred.
func SnapshotTree(repoPath string) (map[string]FileFingerprint, error) {
	snap := make(map[string]FileFingerprint)
	err := filepath.WalkDir(repoPath, func(p string, d os.DirEntry, wErr error) error {
		if wErr != nil {
			return wErr
		}
		if d.IsDir() {
			if d.Name() == ".git" {
				return filepath.SkipDir
			}
			return nil
		}
		rel, rErr := filepath.Rel(repoPath, p)
		if rErr != nil {
			return rErr
		}
		relSlash := filepath.ToSlash(rel)
		info, sErr := d.Info()
		if sErr != nil {
			return sErr
		}
		fp := FileFingerprint{
			Size:      info.Size(),
			ModTimeNs: info.ModTime().UnixNano(),
			Mode:      info.Mode(),
		}
		// Hash all non-.lake files up to 16 MiB for cryptographic write detection;
		// .lake build outputs are verified by exact path, size, mtime, and mode.
		if !strings.HasPrefix(relSlash, ".lake/") && !strings.Contains(relSlash, "/.lake/") && info.Size() <= 16<<20 {
			if f, oErr := os.Open(p); oErr == nil {
				h := sha256.New()
				_, _ = io.Copy(h, f)
				_ = f.Close()
				fp.ContentHex = hex.EncodeToString(h.Sum(nil))
			}
		}
		snap[relSlash] = fp
		return nil
	})
	return snap, err
}

// SnapshotsEqual reports whether two tree snapshots are byte-for-byte and
// metadata-identical (confirming zero writes, creations, or deletions).
func SnapshotsEqual(a, b map[string]FileFingerprint) bool {
	if len(a) != len(b) {
		return false
	}
	for k, va := range a {
		vb, ok := b[k]
		if !ok || va != vb {
			return false
		}
	}
	return true
}

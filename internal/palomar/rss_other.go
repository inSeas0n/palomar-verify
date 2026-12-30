//go:build !windows

package palomar

import (
	"os"
	"runtime"
	"strconv"
	"strings"
)

// currentPeakRSSBytes returns the process peak resident set size (VmHWM) on Linux
// or runtime.MemStats.Sys on other non-Windows platforms.
func currentPeakRSSBytes() uint64 {
	if raw, err := os.ReadFile("/proc/self/status"); err == nil {
		for _, ln := range strings.Split(string(raw), "\n") {
			if strings.HasPrefix(ln, "VmHWM:") {
				fields := strings.Fields(ln)
				if len(fields) >= 2 {
					if kb, pErr := strconv.ParseUint(fields[1], 10, 64); pErr == nil && kb > 0 {
						return kb * 1024
					}
				}
			}
		}
	}
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	return ms.Sys
}

//go:build windows

package palomar

import (
	"runtime"
	"syscall"
	"unsafe"
)

type processMemoryCounters struct {
	CB                         uint32
	PageFaultCount             uint32
	PeakWorkingSetSize         uintptr
	WorkingSetSize             uintptr
	QuotaPeakPagedPoolUsage    uintptr
	QuotaPagedPoolUsage        uintptr
	QuotaPeakNonPagedPoolUsage uintptr
	QuotaNonPagedPoolUsage     uintptr
	PagefileUsage              uintptr
	PeakPagefileUsage          uintptr
}

var (
	psapiDLL              = syscall.NewLazyDLL("psapi.dll")
	procGetProcessMemInfo = psapiDLL.NewProc("GetProcessMemoryInfo")
)

// currentPeakRSSBytes returns the process peak working set (RSS) in bytes on Windows,
// falling back to runtime.MemStats.Sys if unavailable.
func currentPeakRSSBytes() uint64 {
	h, err := syscall.GetCurrentProcess()
	if err == nil {
		var pmc processMemoryCounters
		pmc.CB = uint32(unsafe.Sizeof(pmc))
		r1, _, _ := procGetProcessMemInfo.Call(
			uintptr(h),
			uintptr(unsafe.Pointer(&pmc)),
			uintptr(pmc.CB),
		)
		if r1 != 0 && pmc.PeakWorkingSetSize > 0 {
			return uint64(pmc.PeakWorkingSetSize)
		}
	}
	var ms runtime.MemStats
	runtime.ReadMemStats(&ms)
	return ms.Sys
}

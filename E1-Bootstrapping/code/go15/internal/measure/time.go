// Package measure keeps all measurements in memory until a separate report pass.
package measure

import (
	"runtime"
	"syscall"
	"time"
)

type Stamp struct {
	Wall      time.Time
	CPU       float64
	Faults    int64
	InBlocks  int64
	OutBlocks int64
}
type Duration struct {
	Seconds     float64 `json:"wall_s"`
	CPU         float64 `json:"cpu_s"`
	Major       int64   `json:"major_faults"`
	ReadBlocks  int64   `json:"in_blocks"`
	WriteBlocks int64   `json:"out_blocks"`
}

func Now() Stamp {
	var r syscall.Rusage
	if e := syscall.Getrusage(syscall.RUSAGE_SELF, &r); e != nil {
		panic(e)
	}
	t := time.Now()
	return Stamp{t, float64(r.Utime.Sec+r.Stime.Sec) + float64(r.Utime.Usec+r.Stime.Usec)/1e6, int64(r.Majflt), int64(r.Inblock), int64(r.Oublock)}
}
func (s Stamp) Until(t Stamp) Duration {
	return Duration{t.Wall.Sub(s.Wall).Seconds(), t.CPU - s.CPU, t.Faults - s.Faults, t.InBlocks - s.InBlocks, t.OutBlocks - s.OutBlocks}
}
func (s Stamp) Elapsed() Duration { return s.Until(Now()) }
func PeakRSS() int64 {
	var r syscall.Rusage
	if e := syscall.Getrusage(syscall.RUSAGE_SELF, &r); e != nil {
		panic(e)
	}
	v := int64(r.Maxrss)
	if runtime.GOOS == "linux" {
		v *= 1024
	}
	return v
}

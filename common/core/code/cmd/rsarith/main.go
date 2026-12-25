// Public data arithmetic only. The bridge borrows the caller's memory
// until all workers have joined and does not retain C pointers.
package main

/*
#include <stdint.h>
*/
import "C"
import (
	"research.local/rsbs/internal/basis"
	"sync"
	"unsafe"
)

var plans sync.Map

func plan(m int) *basis.Plan {
	if p, ok := plans.Load(m); ok {
		return p.(*basis.Plan)
	}
	p, _ := plans.LoadOrStore(m, basis.New(m))
	return p.(*basis.Plan)
}

//export rs_basis
func rs_basis(m, n, rows, width, op C.int, base *C.uint64_t) C.int {
	if m < 3 || m > 128 || rows < 0 || rows > 1024 || width < 1 || width > 64 || op < 0 || op > 1 {
		return 1
	}
	p := plan(int(m))
	if p.N() != int(n) {
		return 2
	}
	if rows == 0 {
		return 0
	}
	if base == nil {
		return 3
	}
	step := int(n) * int(width)
	x := unsafe.Slice((*uint64)(unsafe.Pointer(base)), int(rows)*step)
	p.Many(x, int(rows), int(width), op == 1)
	return 0
}
func main() {}

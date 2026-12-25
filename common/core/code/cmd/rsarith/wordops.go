package main

/*
#include <stdint.h>
*/
import "C"

import (
	"encoding/json"
	"math/big"
	"unsafe"

	"research.local/rsbs/internal/wordops"
)

// The C caller owns all uint64 arrays, in little-endian order. C pointers
// and argument descriptors are never retained beyond a single call.
type descriptor struct {
	Widths                       []int
	Factors                      []*big.Int
	Const, Before, Num, Den, Mod *big.Int
	Period                       int
}

func words(p unsafe.Pointer, n int) []uint64 {
	return unsafe.Slice((*uint64)(p), n)
}

//export rs_linear
func rs_linear(n, w, count C.int, ptrs unsafe.Pointer, dst *C.uint64_t, j *C.char) C.int {
	if n <= 0 || n > 1<<26 || count < 0 || count > 128 || w < 1 || w > 64 || ptrs == nil && count > 0 || dst == nil || j == nil {
		return 1
	}
	var d descriptor
	if err := json.Unmarshal([]byte(C.GoString(j)), &d); err != nil {
		return 2
	}
	if len(d.Widths) != int(count) || len(d.Factors) != int(count) || d.Const == nil || d.Before == nil || d.Num == nil || d.Den == nil || d.Mod == nil {
		return 3
	}
	raw := unsafe.Slice((*unsafe.Pointer)(ptrs), int(count))
	terms := make([]wordops.Term, int(count))
	for k, p := range raw {
		v := d.Widths[k]
		if p == nil || v < 1 || v > 64 || d.Factors[k] == nil {
			return 4
		}
		terms[k] = wordops.Term{Data: words(p, int(n)*v), Width: v, Factor: d.Factors[k]}
	}
	op := wordops.Map{Constant: d.Const, Before: d.Before, Num: d.Num, Den: d.Den, Mod: d.Mod, Period: d.Period}
	if err := wordops.Linear(words(unsafe.Pointer(dst), int(n)*int(w)), int(w), terms, op); err != nil {
		return 5
	}
	return 0
}

//export rs_digits
func rs_digits(n, w, to, count C.int, src, dst *C.uint64_t, base *C.char) C.int {
	if n <= 0 || n > 1<<26 || w < 1 || w > 64 || to < 1 || to > 64 || count < 1 || count > 64 || src == nil || dst == nil || base == nil {
		return 1
	}
	d, ok := new(big.Int).SetString(C.GoString(base), 10)
	if !ok {
		return 2
	}
	if err := wordops.Digits(words(unsafe.Pointer(dst), int(n)*int(to)*int(count)), words(unsafe.Pointer(src), int(n)*int(w)), int(to), int(w), int(count), d); err != nil {
		return 3
	}
	return 0
}

//export rs_rns
func rs_rns(n, w, count C.int, src, dst, primes *C.uint64_t) C.int {
	if n <= 0 || n > 1<<27 || w < 1 || w > 64 || count < 1 || count > 1024 || src == nil || dst == nil || primes == nil {
		return 1
	}
	if err := wordops.Residues(words(unsafe.Pointer(dst), int(n)*int(count)), words(unsafe.Pointer(src), int(n)*int(w)), int(w), words(unsafe.Pointer(primes), int(count))); err != nil {
		return 2
	}
	return 0
}

//export rs_crt
func rs_crt(n, w, count C.int, src, dst, primes *C.uint64_t, bound, modulus *C.char) C.int {
	if n <= 0 || n > 1<<26 || w < 1 || w > 64 || count < 1 || count > 64 || src == nil || dst == nil || primes == nil || bound == nil || modulus == nil {
		return 1
	}
	b, ok := new(big.Int).SetString(C.GoString(bound), 10)
	if !ok {
		return 2
	}
	q, ok := new(big.Int).SetString(C.GoString(modulus), 10)
	if !ok {
		return 3
	}
	plan, err := wordops.NewCRT(words(unsafe.Pointer(primes), int(count)), b, q)
	if err != nil {
		return 4
	}
	if err = plan.Recover(words(unsafe.Pointer(dst), int(n)*int(w)), words(unsafe.Pointer(src), int(n)*int(count)), int(w)); err != nil {
		return 5
	}
	return 0
}

//export rs_project_round
func rs_project_round(n, w, width C.int, src, dst *C.uint64_t, ks, ts, bs *C.char) C.int {
	if n <= 0 || n > 1<<26 || w < 1 || w > 64 || width < 1 || width > 64 || src == nil || dst == nil ||
		ks == nil || ts == nil || bs == nil {
		return 1
	}
	K, ok := new(big.Int).SetString(C.GoString(ks), 10)
	if !ok {
		return 2
	}
	T, ok := new(big.Int).SetString(C.GoString(ts), 10)
	if !ok {
		return 2
	}
	b, ok := new(big.Int).SetString(C.GoString(bs), 10)
	if !ok {
		return 2
	}
	err := wordops.ProjectRound(words(unsafe.Pointer(dst), int(n)*int(w)),
		words(unsafe.Pointer(src), int(n)*int(width)), int(w), int(width), K, T, b)
	if err == wordops.ErrAmbiguous {
		return 8
	}
	if err != nil {
		return 3
	}
	return 0
}

//export rs_affine_residues
func rs_affine_residues(n, nt, period, count C.int, ptrs unsafe.Pointer, dst, ps, coeff *C.uint64_t) C.int {
	if n < 1 || n > 1<<23 || nt < 1 || nt > 64 || period < 1 || count < 1 || count > 16 || ptrs == nil || dst == nil || ps == nil || coeff == nil {
		return 1
	}
	inputs := make([][]uint64, int(count))
	size := int(n) * int(nt)
	for j, p := range unsafe.Slice((*unsafe.Pointer)(ptrs), int(count)) {
		if p == nil {
			return 2
		}
		inputs[j] = words(p, size)
	}
	if err := wordops.AffineResidues(words(unsafe.Pointer(dst), size), inputs, words(unsafe.Pointer(ps), int(nt)), words(unsafe.Pointer(coeff), int(nt)*(int(count)+1)), int(period)); err != nil {
		return 3
	}
	return 0
}

//export rs_center_guard
func rs_center_guard(n, w, width C.int, src, dst *C.uint64_t, ds, bs *C.char) C.int {
	if n < 1 || n > 1<<26 || w < 1 || w > 64 || width < 1 || width > 64 || src == nil || dst == nil || ds == nil || bs == nil {
		return 1
	}
	d, ok := new(big.Int).SetString(C.GoString(ds), 10)
	if !ok {
		return 2
	}
	b, ok := new(big.Int).SetString(C.GoString(bs), 10)
	if !ok {
		return 2
	}
	err := wordops.CenterGuard(words(unsafe.Pointer(dst), int(n)*int(w)), words(unsafe.Pointer(src), int(n)*int(width)), int(w), int(width), d, b)
	if err == wordops.ErrAmbiguous {
		return 8
	}
	if err != nil {
		return 3
	}
	return 0
}

//export rs_project_wire
func rs_project_wire(rows, step, width, count C.int, ptrs, dst, primes unsafe.Pointer, den *C.char, slow *C.uint64_t) C.int {
	if rows < 1 || rows > 4096 || step < 1 || step > 1<<24 || width < 1 || width > 512 ||
		count < 1 || count > 64 || int64(rows)*int64(step) > 1<<28 ||
		ptrs == nil || dst == nil || primes == nil || den == nil || slow == nil {
		return 1
	}
	W, ok := new(big.Int).SetString(C.GoString(den), 10)
	if !ok {
		return 2
	}
	data := make([][]byte, int(rows))
	for j, p := range unsafe.Slice((*unsafe.Pointer)(ptrs), int(rows)) {
		if p == nil {
			return 3
		}
		data[j] = unsafe.Slice((*byte)(p), int(step)*int(width))
	}
	n := int(rows) * int(step)
	z, err := wordops.ProjectWire(words(dst, n*int(count)), data, int(step), int(width), words(primes, int(count)), W)
	if err != nil {
		return 4
	}
	*slow = C.uint64_t(z)
	return 0
}

//export rs_radix80
func rs_radix80(n, w, count, wide C.int, src, dst *C.uint64_t) C.int {
	if n <= 0 || n > 1<<26 || w < 1 || w > 18 || count < 1 || count > 9 || src == nil || dst == nil || (wide != 0 && wide != 1) {
		return 1
	}
	if err := wordops.Rows80(words(unsafe.Pointer(dst), int(n)*3*int(count)), words(unsafe.Pointer(src), int(n)*int(w)), int(w), int(count), wide != 0); err != nil {
		return 3
	}
	return 0
}

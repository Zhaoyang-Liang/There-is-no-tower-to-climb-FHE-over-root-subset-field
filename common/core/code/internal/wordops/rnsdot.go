package wordops

import "math/bits"

// One 128-bit dot product replaces a chain of width divisions. R=2^64.
// w+1 <= floor((R-1)/p) ensures the sum plus a Montgomery correction
// always fits in two words. The top bit denotes a signed subtraction of R^w.
type residueDot struct {
	p, negInverse, reciprocal uint64
	factors                   []uint64
}

func planDot(p uint64, w int) *residueDot {
	if w < 1 || p < 3 || p&1 == 0 || uint64(w)+1 > ^uint64(0)/p {
		return nil
	}
	inv := uint64(1)
	for i := 0; i < 6; i++ {
		inv *= 2 - p*inv
	}
	b := &residueDot{p, 0 - inv, ^uint64(0) / p, make([]uint64, w)}
	r := uint64(1)
	for i := range b.factors {
		_, r = bits.Div64(r, 0, p)
		b.factors[i] = r
	}
	return b
}

func (b *residueDot) apply(a []uint64) uint64 {
	var lo, hi uint64
	for j, k := range b.factors {
		h, l := bits.Mul64(a[j], k)
		v, c := bits.Add64(lo, l, 0)
		lo = v
		hi += h + c
	}
	p := b.p
	h, l := bits.Mul64(lo*b.negInverse, p)
	_, c := bits.Add64(lo, l, 0)
	r := hi + h + c
	// For odd p > 1, (R-1)/p and R/p have the same integer part.
	// This estimate undercounts floor(r/p) by at most one.
	q, _ := bits.Mul64(r, b.reciprocal)
	r -= q * p
	if r >= p {
		r -= p
	}
	if a[len(a)-1]>>63 != 0 {
		r += p - b.factors[len(a)-1]
		if r >= p {
			r -= p
		}
	}
	return r
}

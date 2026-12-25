package wordops

import "math/big"

// A common shift replaces expensive per-coefficient multi-word divisions.
// xa[j] and c are rounded numerator/denominator weights times 2^k.
// Rounding is certified in fixed point. A coefficient within the guard
// interval of a half-integer always uses exact integer division.
type fixedMap struct {
	xa      []*big.Int
	c, half *big.Int
	k       uint
	width   int
	unit    int
	sign    int
}

func newFixedMap(in []Term, op Map, width int) *fixedMap {
	k := uint(64 * (width + 1))
	half := new(big.Int).Lsh(big.NewInt(1), k-1)
	dh := new(big.Int).Rsh(op.Den, 1)
	weight := func(f *big.Int) *big.Int {
		z := new(big.Int).Mul(f, op.Num)
		z.Lsh(z, k)
		return z.Div(z.Add(z, dh), op.Den)
	}
	u := &fixedMap{xa: make([]*big.Int, len(in)), c: weight(op.Constant), half: half, k: k, width: width, unit: -1}
	for j, t := range in {
		u.xa[j] = weight(t.Factor)
		if u.unit < 0 && u.xa[j].BitLen() == int(k)+1 && u.xa[j].TrailingZeroBits() == k {
			u.unit = j
			u.sign = u.xa[j].Sign()
		}
	}
	return u
}

// For <=128 terms and magnitude <=2^(64*width-1) the summed error
// in units 2^(-64) is <=32+2^(-64*width-1). The two adjacent endpoints
// are conservatively excluded as well. Distance to Z+1/2 is invariant
// under sign reversal.
func away(z *big.Int, width int, guard uint64) bool {
	v := z.Bits()
	const h = uint64(1) << 63
	if len(v) <= width {
		return guard < h
	}
	mid := uint64(v[width])
	return mid < h-guard || mid > h+guard
}

func (u *fixedMap) apply(x, y, z *big.Int, tmp []uint64, in []Term, i int, constant bool) bool {
	if constant {
		z.Set(u.c)
	} else {
		z.SetInt64(0)
	}
	for j, a := range in {
		f := u.xa[j]
		if j != u.unit && f.Sign() != 0 {
			read(x, a.Data[i*a.Width:(i+1)*a.Width], tmp)
			y.Mul(x, f)
			z.Add(z, y)
		}
	}
	if !away(z, u.width, 64) {
		return false
	}
	z.Rsh(z.Add(z, u.half), u.k)
	if u.unit >= 0 {
		a := in[u.unit]
		read(x, a.Data[i*a.Width:(i+1)*a.Width], tmp)
		if u.sign < 0 {
			z.Sub(z, x)
		} else {
			z.Add(z, x)
		}
	}
	return true
}

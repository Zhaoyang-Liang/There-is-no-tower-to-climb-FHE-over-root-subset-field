package wordops

// Reconstruct centered public polynomial coefficients in a target modulus.
// A fixed-point interval certifies each lift. Uncertain cells go through
// exact integer arithmetic and the same magnitude test as the reference.

import (
	"errors"
	"math/big"
	"math/bits"
)

var ErrCRTBound = errors.New("CRT coefficient outside the supplied bound")

type crtRow struct {
	p, inverse, reciprocal uint64
	weight                 []uint64
	cofactor               *big.Int
}
type CRT struct {
	direct                  *directCRT
	rows                    []crtRow
	product, bound, modulus *big.Int
	cert                    []uint64
	q, half                 []uint64
	adjust                  []uint64
	safe                    bool
	minWidth                int
}

func little(v *big.Int, n int) []uint64 {
	a := make([]uint64, n)
	for j, w := range v.Bits() {
		a[j] = uint64(w)
	}
	return a
}

// For each prime one padded vector contains three independent sums:
//
//	[0:4]  floor(2^192/p_i) for deciding the signed lift;
//	[4:8]  floor(2^128*c_i/q) for reducing in the target modulus;
//	[8:]   c_i = (M/p_i) mod q.
//
// The two four-word sums never carry into the next field, since the
// number of primes is <=64 and each prime has at most 60 bits.
func crtVector(p uint64, c, q *big.Int, w int) []uint64 {
	v := make([]uint64, 8+w)
	if p != 0 {
		z := new(big.Int).Lsh(one, 192)
		z.Quo(z, new(big.Int).SetUint64(p))
		copy(v, little(z, 4))
	}
	y := new(big.Int).Lsh(c, 128)
	y.Quo(y, q)
	copy(v[4:8], little(y, 4))
	copy(v[8:], little(c, w))
	return v
}

func NewCRT(primes []uint64, bound, q *big.Int) (*CRT, error) {
	if bits.UintSize != 64 || len(primes) < 1 || len(primes) > 64 || bound == nil || q == nil || q.Cmp(one) <= 0 || bound.Sign() < 0 || q.BitLen() > 4096 {
		return nil, ErrShape
	}
	m := big.NewInt(1)
	for _, p := range primes {
		if p < 2 || p >= 1<<60 || p&1 == 0 {
			return nil, ErrShape
		}
		m.Mul(m, new(big.Int).SetUint64(p))
	}
	if m.Cmp(new(big.Int).Lsh(bound, 1)) <= 0 {
		return nil, ErrCRTBound
	}
	w := (q.BitLen() + 1 + 63) / 64 // the residual after truncated division is below 2q.
	c := &CRT{product: m, bound: new(big.Int).Set(bound), modulus: new(big.Int).Set(q),
		q: little(q, w), half: little(new(big.Int).Rsh(new(big.Int).Add(q, one), 1), w), minWidth: (q.BitLen() + 63) / 64}
	t := new(big.Int).Lsh(bound, 192)
	t.Quo(t, m)
	e := new(big.Int).Lsh(big.NewInt(int64(len(primes))), 60)
	t.Sub(t, e)
	c.safe = t.Sign() >= 0
	if c.safe {
		c.cert = little(t, 3)
	}
	for _, p := range primes {
		pj := new(big.Int).SetUint64(p)
		a := new(big.Int).Quo(m, pj)
		inv := new(big.Int).ModInverse(a, pj)
		if inv == nil {
			return nil, ErrShape
		}
		u := inv.Uint64()
		r, _ := bits.Div64(u, 0, p)
		r0 := new(big.Int).Mod(a, q)
		c.rows = append(c.rows, crtRow{p, u, r, crtVector(p, r0, q, w), a})
	}
	adjust := new(big.Int).Mod(new(big.Int).Neg(m), q)
	c.adjust = crtVector(0, adjust, q, w)
	c.direct = directPlan(c)
	return c, nil
}

func compareWords(a, b []uint64) int {
	for j := len(a) - 1; j >= 0; j-- {
		if a[j] > b[j] {
			return 1
		}
		if a[j] < b[j] {
			return -1
		}
	}
	return 0
}

func addTimes(a, b []uint64, k uint64) {
	var r uint64
	for j, v := range b {
		h, l := bits.Mul64(v, k)
		z, c := bits.Add64(l, r, 0)
		y, d := bits.Add64(a[j], z, 0)
		r = h + c + d
		a[j] = y
	}
}

func subTimes(a, b []uint64, k uint64) {
	var r uint64
	for j := range a {
		h, l := bits.Mul64(b[j], k)
		z, c := bits.Add64(l, r, 0)
		y, d := bits.Sub64(a[j], z, 0)
		r = h + c + d
		a[j] = y
	}
}

func subWords(x, y []uint64) {
	var borrow uint64
	for j, v := range y {
		x[j], borrow = bits.Sub64(x[j], v, borrow)
	}
}

func (r *crtRow) normalize(v uint64) uint64 {
	h, _ := bits.Mul64(v, r.reciprocal)
	x := v*r.inverse - h*r.p
	if x >= r.p {
		x -= r.p
	}
	return x
}

func (p *CRT) exact(dst, digits []uint64) error {
	var s, x, y big.Int
	for j, u := range digits {
		y.Mul(x.SetUint64(u), p.rows[j].cofactor)
		s.Add(&s, &y)
	}
	centered(&s, p.product, x.Rsh(p.product, 1))
	if s.CmpAbs(p.bound) > 0 {
		return ErrCRTBound
	}
	centered(&s, p.modulus, x.Rsh(p.modulus, 1))
	return put(dst, &s)
}

// Recover accepts prime-major canonical residues and writes signed little
// endian integers. The caller provides non-overlapping buffers.
func (p *CRT) Recover(dst, src []uint64, width int) error {
	if width < p.minWidth || len(dst) == 0 || len(dst)%width != 0 {
		return ErrShape
	}
	n := len(dst) / width
	if len(src) != n*len(p.rows) {
		return ErrShape
	}
	if p.direct != nil {
		return p.directRecover(dst, src, width, n)
	}
	return parallel(n, 256, func(lo, hi int) error {
		acc := make([]uint64, len(p.adjust))
		digits := make([]uint64, len(p.rows))
		var dist [3]uint64
		for i := lo; i < hi; i++ {
			clear(acc)
			for j := range p.rows {
				row := &p.rows[j]
				v := src[j*n+i]
				if v >= row.p {
					return ErrShape
				}
				u := row.normalize(v)
				digits[j] = u
				addTimes(acc, row.weight, u)
			}
			y := dst[i*width : (i+1)*width]
			k := acc[3]
			if acc[2]>>63 != 0 {
				k++
				c := uint64(1)
				for j := range dist {
					dist[j], c = bits.Add64(^acc[j], 0, c)
				}
			} else {
				copy(dist[:], acc[:3])
			}
			if !p.safe || compareWords(dist[:], p.cert) > 0 {
				if err := p.exact(y, digits); err != nil {
					return err
				}
				continue
			}
			if k != 0 {
				addTimes(acc, p.adjust, k)
			}
			v := acc[8:]
			subTimes(v, p.q, acc[6])
			if acc[7] != 0 {
				subTimes(v[1:], p.q, acc[7])
			}
			if compareWords(v, p.q) >= 0 {
				subWords(v, p.q)
			}
			neg := compareWords(v, p.half) >= 0
			if neg {
				subWords(v, p.q)
			}
			size := copy(y, v)
			if neg {
				for j := size; j < width; j++ {
					y[j] = ^uint64(0)
				}
			} else {
				clear(y[size:])
			}
		}
		return nil
	})
}

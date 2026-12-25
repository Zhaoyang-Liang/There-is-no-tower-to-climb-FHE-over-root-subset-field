package wordops

// Convert packed unsigned PUBLIC key coordinates directly into the
// auxiliary residue product. Padded signed intermediates and division per
// coefficient are avoided. An interval test decides when exact division
// is still required. All projection plans depend only on public moduli.
import (
	"encoding/binary"
	"math/big"
	"math/bits"
	"sync/atomic"
)

type quotientLimb struct{ lo, hi uint64 }
type wirePlan struct {
	W, S, half *big.Int
	residue    []*residueDot
	beta       []quotientLimb
}

func newWirePlan(mod []uint64, W *big.Int, width int) (*wirePlan, error) {
	n := (width + 7) / 8
	if width < 1 || width > 512 || len(mod) < 1 || len(mod) > 64 || W == nil || W.Cmp(one) <= 0 || W.BitLen() > 4096 || W.Bit(0) == 0 {
		return nil, ErrShape
	}
	h := &wirePlan{W: W, S: big.NewInt(1), half: new(big.Int).Rsh(new(big.Int).Set(W), 1), beta: make([]quotientLimb, n)}
	for _, p := range mod {
		dot := planDot(p, n+2)
		if dot == nil {
			return nil, ErrShape
		}
		h.residue = append(h.residue, dot)
		h.S.Mul(h.S, new(big.Int).SetUint64(p))
	}
	var u, q, r, v, m big.Int
	for j := 0; j < n; j++ {
		u.Lsh(h.S, uint(64*j))
		q.QuoRem(&u, W, &r)
		r.Lsh(&r, 128)
		r.Quo(&r, W)
		h.beta[j] = quotientLimb{r.Uint64(), r.Rsh(&r, 64).Uint64()}
		u.Lsh(&q, 64)
		for _, dot := range h.residue {
			dot.factors[j] = v.Mod(&u, m.SetUint64(dot.p)).Uint64()
		}
	}
	for _, dot := range h.residue {
		_, a := bits.Div64(1, 0, dot.p)
		_, b := bits.Div64(a, 0, dot.p)
		dot.factors[n] = a
		dot.factors[n+1] = b
	}
	return h, nil
}

// Add floor(1/2 + sum x_j beta_j / 2^128) in the last two limbs.
// The estimate is one-sided. Its absolute error before the floor is
// strictly less than n/2^64. An ambiguous value takes the slow path.
func (h *wirePlan) correction(a []uint64) bool {
	var r0, r2, r3 uint64
	r1 := uint64(1) << 63
	for j, k := range h.beta {
		x := a[j]
		top, mid := bits.Mul64(k.hi, x)
		carry, low := bits.Mul64(k.lo, x)
		mid, c := bits.Add64(mid, carry, 0)
		top += c
		r0, c = bits.Add64(r0, low, 0)
		r1, c = bits.Add64(r1, mid, c)
		r2, c = bits.Add64(r2, top, c)
		r3 += c
	}
	n := len(h.beta)
	a[n] = r2
	a[n+1] = r3
	return ^r1 >= uint64(n)
}

// Each row is a separate contiguous little-endian buffer. The returned
// counter is for arithmetic fallbacks, never a list of input coordinates.
func ProjectWire(dst []uint64, rows [][]byte, step, width int, mod []uint64, W *big.Int) (uint64, error) {
	if len(rows) < 1 || step <= 0 || step > 1<<24 || len(rows) > 4096 || len(rows)*step > 1<<28 ||
		len(dst) != len(rows)*step*len(mod) {
		return 0, ErrShape
	}
	h, err := newWirePlan(mod, W, width)
	if err != nil {
		return 0, err
	}
	for _, r := range rows {
		if len(r) != step*width {
			return 0, ErrShape
		}
	}
	n := len(rows) * step
	w := len(h.beta)
	var counter atomic.Uint64
	err = parallel(n, 512, func(lo, hi int) error {
		a := make([]uint64, w+2)
		var fallback uint64
		var x, m, t big.Int
		for i := lo; i < hi; {
			row := i / step
			end := min(hi, (row+1)*step)
			raw := rows[row][(i-row*step)*width:]
			for ; i < end; i++ {
				for j := 0; j < width/8; j++ {
					a[j] = binary.LittleEndian.Uint64(raw[j*8:])
				}
				if width%8 != 0 {
					var v uint64
					for t := width - 1; t >= width&^7; t-- {
						v = v<<8 | uint64(raw[t])
					}
					a[w-1] = v
				}
				raw = raw[width:]
				if h.correction(a) {
					for j, dot := range h.residue {
						dst[j*n+i] = dot.apply(a)
					}
				} else {
					fallback++
					x.SetUint64(0)
					for j := w - 1; j >= 0; j-- {
						x.Lsh(&x, 64)
						x.Add(&x, t.SetUint64(a[j]))
					}
					x.Mul(&x, h.S)
					x.Add(&x, h.half)
					x.Quo(&x, h.W)
					for j, p := range mod {
						dst[j*n+i] = t.Mod(&x, m.SetUint64(p)).Uint64()
					}
				}
			}
		}
		counter.Add(fallback)
		return nil
	})
	return counter.Load(), err
}

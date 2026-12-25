package wordops

// The target is the entire product T and the bound covers every centered
// value. Recover the canonical lift by looking at only the top 57 bits of
// T and the corresponding top of the cofactor sum. No approximate answer
// leaves this function.
import "math/big"

type directCRT struct {
	q, mid      []uint64
	coeff       [][]uint64
	bits, word  int
	denominator uint64
}

func directPlan(p *CRT) *directCRT {
	t := p.product
	if t.Cmp(p.modulus) != 0 || new(big.Int).Rsh(new(big.Int).Set(t), 1).Cmp(p.bound) != 0 {
		return nil
	}
	// 64 summands each < T. Work with six extra *unsigned* bits.
	w := (t.BitLen() + 6 + 63) / 64
	shift := max(0, t.BitLen()-57)
	d := new(big.Int).Rsh(new(big.Int).Set(t), uint(shift)).Uint64()
	if shift > 0 {
		d++
	} // T is odd
	h := new(big.Int).Add(t, one)
	r := &directCRT{q: little(t, w), mid: little(h.Rsh(h, 1), w), bits: shift % 64, word: shift / 64, denominator: d}
	for j := range p.rows {
		r.coeff = append(r.coeff, little(p.rows[j].cofactor, w))
	}
	return r
}

func (p *CRT) directRecover(dst, src []uint64, width, n int) error {
	t := p.direct
	if len(p.rows) == 1 {
		q := p.rows[0].p
		return parallel(n, 1024, func(lo, hi int) error {
			for i := lo; i < hi; i++ {
				x := src[i]
				if x >= q {
					return ErrShape
				}
				if x > q/2 {
					x -= q
				}
				y := dst[i*width : (i+1)*width]
				y[0] = x
				s := uint64(0) - (x >> 63)
				for j := 1; j < width; j++ {
					y[j] = s
				}
			}
			return nil
		})
	}
	return parallel(n, 256, func(lo, hi int) error {
		// The zero word at the end permits a last straddling 64-bit read.
		tmp := make([]uint64, len(t.q)+1)
		v := tmp[:len(t.q)]
		for i := lo; i < hi; i++ {
			clear(v)
			for j := range p.rows {
				r := &p.rows[j]
				x := src[j*n+i]
				if x >= r.p {
					return ErrShape
				}
				addTimes(v, t.coeff[j], r.normalize(x))
			}
			top := tmp[t.word]>>t.bits | tmp[t.word+1]<<(64-t.bits)
			k := top / t.denominator
			subTimes(v, t.q, k)
			if compareWords(v, t.q) >= 0 {
				subWords(v, t.q)
			}
			neg := compareWords(v, t.mid) >= 0
			if neg {
				subWords(v, t.q)
			}
			y := dst[i*width : (i+1)*width]
			u := copy(y, v)
			s := uint64(0)
			if neg {
				s = ^uint64(0)
			}
			for j := u; j < width; j++ {
				y[j] = s
			}
		}
		return nil
	})
}

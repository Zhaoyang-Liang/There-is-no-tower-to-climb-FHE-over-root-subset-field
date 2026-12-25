package wordops

// Exact base-3^80 digits of public evaluation inputs. Split each digit
// into two divisions by B. No key material is used by this routine.
import (
	"math/big"
	"math/bits"
)

const (
	root80   uint64 = 12157665459056928801 // 3^40
	recip80  uint64 = 9542376705020462653  // floor(2^128/B)-2^64
	halfLo80 uint64 = 2194709580691073568
	halfHi80 uint64 = 4006366349089329502
)

// For hi < B, floor((hi*R+lo)*floor(R^2/B)/R^2) is exact or one
// too small. A single subtraction finishes the quotient and remainder.
func divRoot80(hi, lo uint64) (uint64, uint64) {
	a, b := bits.Mul64(hi, recip80)
	c, _ := bits.Mul64(lo, recip80)
	b, v := bits.Add64(b, lo, 0)
	_, w := bits.Add64(b, c, 0)
	q := hi + a + v + w
	j, k := bits.Mul64(q, root80)
	r, f := bits.Sub64(lo, k, 0)
	h, _ := bits.Sub64(hi, j, f)
	t, f := bits.Sub64(r, root80, 0)
	_, borrow := bits.Sub64(h, 0, f)
	return q + (1 - borrow), t + (0-borrow)&root80
}

func splitRoot(a []uint64) uint64 {
	var r uint64
	for j := len(a) - 1; j >= 0; j-- {
		a[j], r = divRoot80(r, a[j])
	}
	return r
}

// Rows80 uses digit-major order. If wide is true the last row is the
// complete remaining quotient, still checked to fit 3 signed limbs.
// Other rows, and the last row if !wide, are bounded by (3^80-1)/2.
func Rows80(dst, src []uint64, width, count int, wide bool) error {
	if bits.UintSize != 64 || width < 1 || width > 18 || count < 1 || count > 9 || len(src) == 0 || len(src)%width != 0 {
		return ErrShape
	}
	n := len(src) / width
	if len(dst) != 3*n*count {
		return ErrShape
	}
	g := new(big.Int).SetUint64(root80)
	g.Mul(g, g)
	offset := new(big.Int).Exp(g, big.NewInt(int64(count-1)), nil)
	offset.Rsh(offset, 1)
	length := max(width, len(offset.Bits())) + 1
	c := little(offset, length)
	return parallel(n, 512, func(lo, hi int) error {
		var words [20]uint64
		for i := lo; i < hi; i++ {
			u := src[i*width : (i+1)*width]
			sign := u[width-1] >> 63
			mask := uint64(0) - sign
			cy := sign
			var add uint64
			for j, v := range u {
				x, k := bits.Add64(v^mask, 0, cy)
				cy = k
				words[j], add = bits.Add64(x, c[j], add)
			}
			for j := width; j < length; j++ {
				words[j], add = bits.Add64(0, c[j], add)
			}
			l := length
			// B > R/2. Since the high input word is at most 1, drop
			// one leading word after the first single-word division.
			for k := 0; k < count-1; k++ {
				r := splitRoot(words[:l])
				if l > 1 && words[l-1] == 0 {
					l--
				}
				s := splitRoot(words[:l])
				if l > 1 && words[l-1] == 0 {
					l--
				}
				b, a := bits.Mul64(s, root80)
				a, t := bits.Add64(a, r, 0)
				b += t
				a, t = bits.Sub64(a, halfLo80, 0)
				b, t = bits.Sub64(b, halfHi80, t)
				j := 3 * (k*n + i)
				dst[j], cy = bits.Add64(a^mask, 0, sign)
				dst[j+1], cy = bits.Add64(b^mask, 0, cy)
				dst[j+2] = ((0 - t) ^ mask) + cy
			}
			for j := 3; j < l; j++ {
				if words[j] != 0 {
					return ErrWidth
				}
			}
			for j := l; j < 3; j++ {
				words[j] = 0
			}
			if words[2]>>63 != 0 || (!wide && (words[2] != 0 || words[1] > halfHi80 || words[1] == halfHi80 && words[0] > halfLo80)) {
				return ErrWidth
			}
			j := 3 * ((count-1)*n + i)
			dst[j], cy = bits.Add64(words[0]^mask, 0, sign)
			dst[j+1], cy = bits.Add64(words[1]^mask, 0, cy)
			dst[j+2] = (words[2] ^ mask) + cy
		}
		return nil
	})
}

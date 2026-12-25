package wordops

import (
	"errors"
	"math/big"
)

// ErrAmbiguous asks the caller to discard the entire output block and
// recompute the exact key switch. No approximate result is accepted.
var ErrAmbiguous = errors.New("projection straddles a rounding boundary")

// ProjectRound rounds x*K/T to an integer modulo K. Here |x - y| <= b/2
// up to an integer multiple of T. Output is accepted only when rounding
// y*K/T gives the same integer modulo K throughout the closed interval.
func ProjectRound(dst, src []uint64, w, width int, K, T, b *big.Int) error {
	if w < 1 || width < 1 || len(src) == 0 || len(src)%width != 0 || len(dst) != len(src)/width*w ||
		K.Cmp(one) <= 0 || T.Cmp(one) <= 0 || T.Bit(0) == 0 || b.Sign() < 0 {
		return ErrShape
	}
	gap := new(big.Int).Mul(K, b)
	if gap.Cmp(T) >= 0 {
		return ErrAmbiguous
	}
	lo := new(big.Int).Sub(T, gap)
	lo.Rsh(lo.Add(lo, one), 1)
	hi := new(big.Int).Add(T, gap)
	hi.Rsh(hi, 1)
	th := new(big.Int).Rsh(T, 1)
	kh := new(big.Int).Rsh(K, 1)
	// Fixed-point lower-cost branch, with a guard for both the key
	// projection and the approximate public multiplier. Values near the
	// guard continue to the exact quotient and remainder test.
	shift := uint(64 * (width + 1))
	u := new(big.Int).Lsh(K, shift)
	u.Div(u.Add(u, th), T)
	half := new(big.Int).Lsh(one, shift-1)
	g := new(big.Int).Lsh(gap, 63)
	guard := g.Div(g, T).Uint64() + 3
	return parallel(len(src)/width, 1024, func(first, last int) error {
		tmp := make([]uint64, width)
		var x, z, r big.Int
		for i := first; i < last; i++ {
			read(&x, src[i*width:(i+1)*width], tmp)
			z.Mul(&x, u)
			if guard < 1<<63 && away(&z, width, guard) {
				z.Rsh(z.Add(&z, half), shift)
				centered(&z, K, kh)
				if err := put(dst[i*w:(i+1)*w], &z); err != nil {
					return err
				}
				continue
			}
			z.Mul(&x, K)
			z.DivMod(&z, T, &r)
			if r.Cmp(lo) >= 0 && r.Cmp(hi) <= 0 {
				return ErrAmbiguous
			}
			if r.Cmp(th) > 0 {
				z.Add(&z, one)
			}
			centered(&z, K, kh)
			if err := put(dst[i*w:(i+1)*w], &z); err != nil {
				return err
			}
		}
		return nil
	})
}

package wordops

// Public coordinate arithmetic used between adjacent spectral products.
// No input in this file is a secret key or a sampler.
import (
	"math/big"
	"math/bits"
)

// AffineResidues computes one affine map per modulus. Coefficients have
// shape [prime, len(in)+1], constant last. Each input may have more primes
// than the requested prefix. Only the indicated prefix is read.
func AffineResidues(dst []uint64, in [][]uint64, mod, coeff []uint64, period int) error {
	nt, nc := len(mod), len(in)
	if nt < 1 || len(dst) == 0 || len(dst)%nt != 0 || period <= 0 || nc < 1 || nc > 16 || len(coeff) != nt*(nc+1) {
		return ErrShape
	}
	n := len(dst) / nt
	if n%period != 0 {
		return ErrShape
	}
	for _, x := range in {
		if len(x) < len(dst) {
			return ErrShape
		}
	}
	factors := make([]uint64, nt*nc)
	inv := make([]uint64, nt)
	for j, p := range mod {
		if p < 3 || p&1 == 0 || p >= 1<<60 {
			return ErrShape
		}
		u := uint64(1)
		for range 6 {
			u *= 2 - p*u
		}
		inv[j] = 0 - u
		a := coeff[j*(nc+1) : (j+1)*(nc+1)]
		for t, k := range a {
			if k >= p {
				return ErrShape
			}
			if t < nc {
				_, factors[j*nc+t] = bits.Div64(k, 0, p)
			}
		}
	}
	const chunk = 4096
	nb := (n + chunk - 1) / chunk
	err := parallel(nt*nb, 1, func(lo, hi int) error {
		for task := lo; task < hi; task++ {
			j, i := task/nb, (task%nb)*chunk
			p := mod[j]
			neg := inv[j]
			alpha := factors[j*nc : (j+1)*nc]
			end := j*n + min(n, i+chunk)
			for u := j*n + i; u < end; u++ {
				var a, b uint64
				for t, k := range alpha {
					x := in[t][u]
					if x >= p {
						return ErrShape
					}
					h, l := bits.Mul64(x, k)
					var c uint64
					a, c = bits.Add64(a, l, 0)
					b += h + c
				}
				// <= 16 products < p^2, so a+R*b < p*R and one
				// Montgomery reduction gives a value strictly below 2*p.
				h, l := bits.Mul64(a*neg, p)
				_, c := bits.Add64(a, l, 0)
				y := b + h + c
				if y >= p {
					y -= p
				}
				dst[u] = y
			}
		}
		return nil
	})
	if err != nil {
		return err
	}
	for j, p := range mod {
		c := coeff[j*(nc+1)+nc]
		if c == 0 {
			continue
		}
		for i := j * n; i < (j+1)*n; i += period {
			v := dst[i] + c
			if v >= p {
				v -= p
			}
			dst[i] = v
		}
	}
	return nil
}

// CenterGuard returns center_D(x) only if the closed uncertainty interval
// [x-b/2,x+b/2] stays in a single nearest-integer cell after division by D.
// If any coordinate fails, the caller discards the entire array.
func CenterGuard(dst, src []uint64, w, width int, d, b *big.Int) error {
	if w < 1 || width < 1 || len(src) == 0 || len(src)%width != 0 || len(dst) != len(src)/width*w || d == nil || b == nil || d.Cmp(one) <= 0 || d.Bit(0) == 0 || b.Sign() < 0 {
		return ErrShape
	}
	if b.Cmp(d) >= 0 {
		return ErrAmbiguous
	}
	half := new(big.Int).Rsh(d, 1)
	limit := new(big.Int).Sub(d, b)
	limit.Rsh(limit.Sub(limit, one), 1) // 2*abs(r)+b < D
	return parallel(len(src)/width, 1024, func(first, last int) error {
		tmp := make([]uint64, width)
		var x, z big.Int
		for i := first; i < last; i++ {
			read(&x, src[i*width:(i+1)*width], tmp)
			z.Set(&x)
			centered(&z, d, half)
			if z.CmpAbs(limit) > 0 {
				return ErrAmbiguous
			}
			if err := put(dst[i*w:(i+1)*w], &z); err != nil {
				return err
			}
		}
		return nil
	})
}

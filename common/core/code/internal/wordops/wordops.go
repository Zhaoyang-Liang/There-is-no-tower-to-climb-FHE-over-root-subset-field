// Package wordops implements bulk operations on signed, little-endian
// two's-complement coefficients of PUBLIC ciphertexts and public constants.
// It does not sample keys or process secret material.
package wordops

import (
	"errors"
	"math/big"
	"math/bits"
	"runtime"
	"sync"
	"unsafe"
)

var ErrShape = errors.New("invalid arithmetic extent or modulus")
var ErrWidth = errors.New("signed width exhausted")
var one = big.NewInt(1)

func parallel(n, grain int, fn func(lo, hi int) error) error {
	workers := min(max(1, n/grain), runtime.GOMAXPROCS(0))
	if workers == 1 {
		return fn(0, n)
	}
	var wg sync.WaitGroup
	err := make([]error, workers)
	for i := range workers {
		wg.Add(1)
		go func() {
			defer wg.Done()
			err[i] = fn(i*n/workers, (i+1)*n/workers)
		}()
	}
	wg.Wait()
	for _, e := range err {
		if e != nil {
			return e
		}
	}
	return nil
}

// read takes a short-lived, read-only view of a nonnegative input.
// Negative values are decoded into per-worker scratch space.
func read(z *big.Int, a, tmp []uint64) {
	if a[len(a)-1]>>63 == 0 {
		z.SetBits(unsafe.Slice((*big.Word)(unsafe.Pointer(&a[0])), len(a)))
		return
	}
	c := uint64(1)
	for j, w := range a {
		tmp[j], c = bits.Add64(^w, 0, c)
	}
	z.SetBits(unsafe.Slice((*big.Word)(unsafe.Pointer(&tmp[0])), len(a)))
	z.Neg(z)
}

func put(dst []uint64, z *big.Int) error {
	u := z.Bits()
	if len(u) > len(dst) {
		return ErrWidth
	}
	for j, v := range u {
		dst[j] = uint64(v)
	}
	clear(dst[len(u):])
	if z.Sign() < 0 {
		c := uint64(1)
		for j, w := range dst {
			dst[j], c = bits.Add64(^w, 0, c)
		}
		if dst[len(dst)-1]>>63 == 0 {
			return ErrWidth
		}
	} else if dst[len(dst)-1]>>63 != 0 {
		return ErrWidth
	}
	return nil
}
func centered(z, m, half *big.Int) {
	// Public linear maps often enter this function already centered or
	// one wrap away. Use the interval [-floor(m/2),ceil(m/2)-1].
	if z.BitLen() <= m.BitLen()+1 {
		c := z.CmpAbs(half)
		if c < 0 || (c == 0 && (z.Sign() < 0 || m.Bit(0) != 0)) {
			return
		}
		if z.Sign() < 0 {
			z.Add(z, m)
		} else {
			z.Sub(z, m)
		}
		c = z.CmpAbs(half)
		if c < 0 || (c == 0 && (z.Sign() < 0 || m.Bit(0) != 0)) {
			return
		}
	}
	z.Add(z, half)
	z.Mod(z, m)
	z.Sub(z, half)
}
func power2(d *big.Int) bool { return d.Sign() > 0 && d.BitLen() == int(d.TrailingZeroBits())+1 }

type Term struct {
	Data   []uint64
	Width  int
	Factor *big.Int
}
type Map struct {
	Constant, Before, Num, Den, Mod *big.Int
	Period                          int
}

// Linear computes center_M(floor((num*center_B(c+sum a_i x_i)+floor(den/2))/den)).
// B=0 means no inner centering. A constant, if present, applies only to
// the first coefficient of component 0 at stride Period. Output never aliases input.
func Linear(dst []uint64, w int, in []Term, op Map) error {
	if bits.UintSize != 64 || w < 1 || len(dst) == 0 || len(dst)%w != 0 || op.Mod.Cmp(one) <= 0 || op.Before.Sign() < 0 || op.Den.Sign() <= 0 || op.Period <= 0 {
		return ErrShape
	}
	n := len(dst) / w
	mw := 1
	for _, x := range in {
		if x.Width <= 0 || len(x.Data) != n*x.Width || x.Factor == nil {
			return ErrShape
		}
		mw = max(mw, x.Width)
	}
	// Round(x*a/b) is unchanged after reducing a/b. Centering before
	// that rounding is redundant when the input wrap maps to a multiple
	// of the output modulus. Both checks are public and made once.
	if op.Num.Cmp(one) != 0 && op.Den.Cmp(one) != 0 {
		g := new(big.Int).GCD(nil, nil, op.Num, op.Den)
		if g.Cmp(one) > 0 {
			op.Num = new(big.Int).Quo(op.Num, g)
			op.Den = new(big.Int).Quo(op.Den, g)
		}
	}
	pre := op.Before.Sign() > 0
	if pre {
		delta := new(big.Int).Mul(op.Before, op.Num)
		unit := new(big.Int).Mul(op.Den, op.Mod)
		pre = delta.Mod(delta, unit).Sign() != 0
	}
	bh, mh, dh := new(big.Int).Rsh(op.Before, 1), new(big.Int).Rsh(op.Mod, 1), new(big.Int).Rsh(op.Den, 1)
	mul := op.Num.Cmp(one) != 0
	div := op.Den.Cmp(one) != 0
	shift := power2(op.Den)
	up := power2(op.Num)
	ud := op.Num.TrailingZeroBits()
	d := op.Den.TrailingZeroBits()
	var fast *fixedMap
	if !pre && !shift && op.Den.BitLen() >= 66 && len(in) <= 3 && n >= 256 {
		fast = newFixedMap(in, op, mw)
	}
	return parallel(n, 1024, func(lo, hi int) error {
		var x, y, z big.Int
		tmp := make([]uint64, mw)
		for i := lo; i < hi; i++ {
			if fast != nil && fast.apply(&x, &y, &z, tmp, in, i, i%op.Period == 0) {
				centered(&z, op.Mod, mh)
				if err := put(dst[i*w:(i+1)*w], &z); err != nil {
					return err
				}
				continue
			}
			if i%op.Period == 0 {
				z.Set(op.Constant)
			} else {
				z.SetInt64(0)
			}
			for j := range in {
				a := &in[j]
				if a.Factor.Sign() == 0 {
					continue
				}
				read(&x, a.Data[i*a.Width:(i+1)*a.Width], tmp)
				if a.Factor.IsInt64() {
					switch a.Factor.Int64() {
					case 1:
						z.Add(&z, &x)
						continue
					case -1:
						z.Sub(&z, &x)
						continue
					}
				}
				y.Mul(&x, a.Factor)
				z.Add(&z, &y)
			}
			if pre {
				centered(&z, op.Before, bh)
			}
			if mul {
				if up {
					z.Lsh(&z, ud)
				} else {
					z.Mul(&z, op.Num)
				}
			}
			if div {
				z.Add(&z, dh)
				if shift {
					z.Rsh(&z, d)
				} else {
					z.Div(&z, op.Den)
				}
			}
			centered(&z, op.Mod, mh)
			if err := put(dst[i*w:(i+1)*w], &z); err != nil {
				return err
			}
		}
		return nil
	})
}

// Digits emits rows in digit-major order. Each middle digit is centered
// before the next division. Nonzero final carries are errors.
func Digits(dst, src []uint64, w, width, count int, base *big.Int) error {
	if bits.UintSize != 64 || width < 1 || w < 1 || count < 1 || len(src) == 0 || len(src)%width != 0 || base.Cmp(one) <= 0 || base.Bit(0) != 1 {
		return ErrShape
	}
	n := len(src) / width
	if len(dst) != n*w*count {
		return ErrShape
	}
	half := new(big.Int).Rsh(base, 1)
	return parallel(n, 512, func(lo, hi int) error {
		tmp := make([]uint64, width)
		var x, t, q, r big.Int
		for i := lo; i < hi; i++ {
			read(&x, src[i*width:(i+1)*width], tmp)
			u := &x
			for k := range count {
				t.Add(u, half)
				q.DivMod(&t, base, &r)
				r.Sub(&r, half)
				pos := (k*n + i) * w
				if err := put(dst[pos:pos+w], &r); err != nil {
					return err
				}
				u = &q
			}
			if q.Sign() != 0 {
				return ErrWidth
			}
		}
		return nil
	})
}

// Given p=2^60-c with 0<c<2^24, 2^64 = 16c mod p.
// For 0<=r<p and a full limb u, r*16c+u has quotient below
// 256c+16 on division by 2^60. A second fold is strictly below 2p.
const top uint64 = 1 << 60

func reduce60(r, u, p, c uint64) uint64 {
	hi, lo := bits.Mul64(r, c<<4)
	lo, carry := bits.Add64(lo, u, 0)
	hi += carry
	x := (lo & (top - 1)) + ((hi<<4)|(lo>>60))*c
	if x >= p {
		x -= p
	}
	return x
}
func Residues(dst, src []uint64, width int, primes []uint64) error {
	if width <= 0 || len(src) == 0 || len(src)%width != 0 || len(primes) == 0 {
		return ErrShape
	}
	n := len(src) / width
	if len(dst) != n*len(primes) {
		return ErrShape
	}
	for _, p := range primes {
		if p < 2 {
			return ErrShape
		}
	}
	plans := make([]*residueDot, len(primes))
	if width >= 3 {
		for j, p := range primes {
			plans[j] = planDot(p, width)
		}
	}
	const block = 2048
	nb := (n + block - 1) / block
	return parallel(nb*len(primes), 1, func(lo, hi int) error {
		for job := lo; job < hi; job++ {
			j, start := job/nb, (job%nb)*block
			end := min(start+block, n)
			out := dst[j*n : (j+1)*n]
			p := primes[j]
			c := top - p
			if dot := plans[j]; dot != nil {
				for i := start; i < end; i++ {
					out[i] = dot.apply(src[i*width : (i+1)*width])
				}
			} else if c > 0 && c < 1<<24 {
				for i := start; i < end; i++ {
					a := src[i*width : (i+1)*width]
					r := (a[width-1] >> 63) * (p - 1)
					for k := width - 1; k >= 0; k-- {
						r = reduce60(r, a[k], p, c)
					}
					out[i] = r
				}
			} else {
				for i := start; i < end; i++ {
					a := src[i*width : (i+1)*width]
					r := (a[width-1] >> 63) * (p - 1)
					for k := width - 1; k >= 0; k-- {
						_, r = bits.Div64(r, a[k], p)
					}
					out[i] = r
				}
			}
		}
		return nil
	})
}

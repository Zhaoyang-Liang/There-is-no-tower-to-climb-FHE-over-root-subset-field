// Package uniform measures exact uniform interval sampling. It is restricted
// to isolated public benchmark arrays. It never reads or writes keys.
package uniform

import (
	"encoding/binary"
	"errors"
	"io"
	"math/big"
	"math/bits"
)

type Plan struct {
	mod, delta  []uint64
	k, e, bytes int
	top         uint64
	fast        bool
}

var ErrRange = errors.New("unsupported near-power-of-two interval or destination")

func words(x *big.Int, n int) []uint64 {
	a := make([]uint64, n)
	for j, w := range x.Bits() {
		a[j] = uint64(w)
	}
	return a
}
func New(mod *big.Int, fast bool) (*Plan, error) {
	if bits.UintSize != 64 || mod == nil || mod.Sign() <= 0 || mod.BitLen() < 3 || mod.BitLen() > 4096 {
		return nil, ErrRange
	}
	k := mod.BitLen() - 1
	n := k/64 + 1
	unit := new(big.Int).Lsh(big.NewInt(1), uint(k))
	d := new(big.Int).Sub(mod, unit)
	size := (k + 8) / 8
	e := size*8 - k
	if fast {
		// Minimize overdraw on a byte-aligned stream, accepting (2^e-1)*mod points.
		target := (k + 15) / 8
		for target >= size {
			e = 8*target - k
			if new(big.Int).Mul(d, big.NewInt((1<<e)-1)).Cmp(unit) < 0 {
				break
			}
			target--
		}
		if target < size {
			return nil, ErrRange
		}
		size = target
	}
	return &Plan{words(mod, n), words(d, n), k, e, size, (uint64(1) << e) - 1, fast}, nil
}
func (p *Plan) Width() int { return len(p.mod) }
func (p *Plan) Bytes() int { return p.bytes }
func (p *Plan) draw(a []uint64, in []byte) bool {
	k, n := p.k, len(p.mod)
	for i := 0; i < k/64; i++ {
		a[i] = binary.LittleEndian.Uint64(in[8*i:])
	}
	j := 8 * (k / 64)
	var lo uint64
	for b := min(j+8, len(in)) - 1; b >= j; b-- {
		lo = (lo << 8) | uint64(in[b])
	}
	mask := (uint64(1) << (k % 64)) - 1
	if !p.fast {
		a[n-1] = lo & (mask*2 + 1)
		var borrow uint64
		for i, u := range p.mod {
			_, borrow = bits.Sub64(a[i], u, borrow)
		}
		return borrow == 1
	}
	a[n-1] = lo & mask
	// Extract exactly the high e bits from the last one or two bytes.
	high := uint64(in[len(in)-1])
	if len(in) > 1 {
		high = (high << 8) | uint64(in[len(in)-2])
	} else {
		high <<= 8
	}
	h := high >> (16 - p.e)
	// With x=h*2^k+l and M=2^k+d, x=h*M + l-h*d. One correction suffices.
	var carry, borrow uint64
	for i, v := range p.delta {
		hi, low := bits.Mul64(v, h)
		w, c := bits.Add64(low, carry, 0)
		carry = hi + c
		a[i], borrow = bits.Sub64(a[i], w, borrow)
	}
	accept := h != p.top || borrow == 1
	add := uint64(0) - borrow
	carry = 0
	for i, v := range p.mod {
		a[i], carry = bits.Add64(a[i], v&add, carry)
	}
	return accept
}

// Fill consumes only the bytes used, even at the final buffer boundary.
// The caller owns the pseudorandom stream. One stream per worker.
func (p *Plan) Fill(dst []uint64, r io.Reader) (int, error) {
	n := len(p.mod)
	if len(dst)%n != 0 || r == nil {
		return 0, ErrRange
	}
	buf := make([]byte, 128*p.bytes)
	read := 0
	for len(dst) > 0 {
		count := min(128, len(dst)/n)
		piece := buf[:count*p.bytes]
		got, err := io.ReadFull(r, piece)
		read += got
		if err != nil {
			return read, err
		}
		for j := 0; j < count; j++ {
			if p.draw(dst[:n], piece[j*p.bytes:(j+1)*p.bytes]) {
				dst = dst[n:]
			}
		}
	}
	return read, nil
}

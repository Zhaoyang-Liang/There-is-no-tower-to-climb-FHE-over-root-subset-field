// Public evaluation-key mask decompression for the retained m=74 fixtures.
// No access to the secret key, key generation randomness or error sampler.
package main

/*
#include <stdint.h>
*/
import "C"

import (
	"crypto/sha3"
	"encoding/binary"
	"math/bits"
	"unsafe"
)

const domain = "RS74-public-a-v1"
const lanes = 8192

// stored integers and the public modulus are both little endian.
func below(x, m []byte) bool {
	for j := len(m) - 1; j >= 0; j-- {
		if x[j] != m[j] {
			return x[j] < m[j]
		}
	}
	return false
}

func fill(out, seed, modulus []byte) int {
	w := len(modulus)
	if len(seed) != 32 || w == 0 || modulus[w-1] == 0 || len(out)%w != 0 {
		return 1
	}
	m := byte(255 >> bits.LeadingZeros8(modulus[w-1]))
	src := make([]byte, len(domain)+32+4)
	copy(src, domain)
	copy(src[len(domain):], seed)
	block := make([]byte, w*lanes)
	h := sha3.NewSHAKE256()
	for ctr := uint32(0); len(out) > 0; ctr++ {
		if ctr == ^uint32(0) {
			return 2
		}
		binary.LittleEndian.PutUint32(src[len(src)-4:], ctr)
		h.Reset()
		if n, err := h.Write(src); n != len(src) || err != nil {
			return 3
		}
		if n, err := h.Read(block); n != len(block) || err != nil {
			return 4
		}
		for i := 0; i < len(block) && len(out) > 0; i += w {
			x := block[i : i+w]
			x[w-1] &= m
			if below(x, modulus) {
				copy(out[:w], x)
				out = out[w:]
			}
		}
	}
	return 0
}

//export public_mask
func public_mask(s, q, dst *C.uint8_t, w, n C.int) C.int {
	if s == nil || q == nil || dst == nil || w < 1 || w > 512 || n < 1 || n > 1<<20 {
		return 5
	}
	seed := unsafe.Slice((*byte)(unsafe.Pointer(s)), 32)
	mod := unsafe.Slice((*byte)(unsafe.Pointer(q)), int(w))
	out := unsafe.Slice((*byte)(unsafe.Pointer(dst)), int(w)*int(n))
	return C.int(fill(out, seed, mod))
}
func main() {}

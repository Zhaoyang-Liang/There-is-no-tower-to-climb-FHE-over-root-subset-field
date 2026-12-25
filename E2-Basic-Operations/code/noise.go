package main

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"github.com/tuneinsight/lattigo/v6/ring"
	"github.com/tuneinsight/lattigo/v6/utils/sampling"
	"os"
	tm "research.local/rsbs/internal/measure"
	"strconv"
	"sync"
)

func main() {
	n, _ := strconv.Atoi(os.Args[2])
	rows, _ := strconv.Atoi(os.Args[3])
	if n < 1 || n > 65536 || rows < 1 || rows > 2000 || rlwe.DefaultXe.Sigma != 3.2 || rlwe.DefaultXe.Bound != 19.2 {
		panic("parameters")
	}
	const q = 786433
	r, e := ring.NewRing(65536, []uint64{q})
	if e != nil {
		panic(e)
	}
	start := tm.Now()
	buf := make([]byte, n*rows)
	var wg sync.WaitGroup
	for t := 0; t < 48; t++ {
		wg.Add(1)
		go func(t int) {
			defer wg.Done()
			p := r.NewPoly()
			for j := t; j < rows; j += 48 {
				key := sha256.Sum256([]byte(os.Args[1] + "/" + strconv.Itoa(j)))
				prng, err := sampling.NewKeyedPRNG(key[:])
				if err != nil {
					panic(err)
				}
				g := ring.NewGaussianSampler(prng, r, rlwe.DefaultXe, false)
				g.Read(p)
				for k, b := range p.Coeffs[0][:n] {
					v := int64(b)
					if v > q/2 {
						v -= q
					}
					if v > 19 || v < -19 {
						panic("bound")
					}
					buf[j*n+k] = byte(int8(v))
				}
			}
		}(t)
	}
	wg.Wait()
	elapsed := start.Elapsed()
	j, _ := json.Marshal(elapsed)
	fmt.Fprintln(os.Stderr, string(j))
	if _, e = os.Stdout.Write(buf); e != nil {
		panic(e)
	}
}

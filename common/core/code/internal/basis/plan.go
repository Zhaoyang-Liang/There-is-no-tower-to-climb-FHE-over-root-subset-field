// Package basis applies the six Vandermonde terms on increasing triples.
// It works over Z/2^w Z as well as small modulus rings. To lift a signed
// result to Z, the caller chooses w with a bound on the inverse row sum.
package basis

import (
	"fmt"
	"math/bits"
	"runtime"
	"sync"
)

type row [5]int
type Plan struct {
	rows  []row
	order []int
	cuts  []int
}

func (p *Plan) N() int  { return len(p.rows) }
func choose3(m int) int { return m * (m - 1) * (m - 2) / 6 }
func New(m int) *Plan {
	if m < 3 || m > 128 {
		panic("unsupported m")
	}
	n := choose3(m)
	p := Plan{rows: make([]row, 0, n), order: make([]int, 0, n), cuts: []int{0}}
	planes := make([][]int, 3*(m-3)+1)
	degree := make([]int, n)
	index := func(a, b, c int) int {
		if a > b {
			a, b = b, a
		}
		if b > c {
			b, c = c, b
		}
		if a > b {
			a, b = b, a
		}
		if a < 0 || c > m-3 {
			return -1
		}
		// Lexicographic rank of the strict triple (a,b+1,c+2).
		return n - choose3(m-a) + (b-a)*(2*m-a-b-3)/2 + c - b
	}
	for a := 0; a <= m-3; a++ {
		for b := a; b <= m-3; b++ {
			for c := b; c <= m-3; c++ {
				k := len(p.rows)
				if index(a, b, c) != k {
					panic(fmt.Sprintf("unexpected rank %d", k))
				}
				r := row{index(a-1, b-1, c+2), index(a-2, b+1, c+1),
					index(a, b-1, c+1), index(a-1, b+1, c), index(a-2, b, c+2)}
				for _, v := range r {
					if v >= 0 && v < k && degree[v] != a+b+c {
						panic("basis total degree")
					}
					if v >= k {
						panic("non-triangular stencil")
					}
				}
				p.rows = append(p.rows, r)
				degree[k] = a + b + c
				planes[a+b+c] = append(planes[a+b+c], k)
			}
		}
	}
	for _, plane := range planes {
		p.order = append(p.order, plane...)
		p.cuts = append(p.cuts, len(p.order))
	}
	return &p
}

// Solve overwrites Schur coordinates by the monomial-symmetric coordinates.
// Each word slice contains an integer in little-endian two's complement.
func (p *Plan) Solve(buf []uint64, width int) {
	if width <= 0 || len(buf) != p.N()*width {
		panic("basis buffer shape")
	}
	for i, r := range p.rows {
		x := buf[i*width : (i+1)*width]
		for k, j := range r {
			if j < 0 {
				continue
			}
			y := buf[j*width : (j+1)*width]
			var carry uint64
			if k < 2 {
				for t := range x {
					x[t], carry = bits.Sub64(x[t], y[t], carry)
				}
			} else {
				for t := range x {
					x[t], carry = bits.Add64(x[t], y[t], carry)
				}
			}
		}
	}
}

// Forward transforms the same storage by visiting the rows in reverse.
func (p *Plan) Forward(buf []uint64, width int) {
	if width <= 0 || len(buf) != p.N()*width {
		panic("basis buffer shape")
	}
	for i := p.N() - 1; i >= 0; i-- {
		x := buf[i*width : (i+1)*width]
		for k, j := range p.rows[i] {
			if j < 0 {
				continue
			}
			y := buf[j*width : (j+1)*width]
			var carry uint64
			if k < 2 {
				for t := range x {
					x[t], carry = bits.Add64(x[t], y[t], carry)
				}
			} else {
				for t := range x {
					x[t], carry = bits.Sub64(x[t], y[t], carry)
				}
			}
		}
	}
}

// No stencil term changes a+b+c, even after reordering its subscripts.
// Parallelize across whole degree planes without synchronization inside a
// plane. The original row order is preserved within each plane.
func (p *Plan) Many(buf []uint64, rows, width int, forward bool) {
	step := width * p.N()
	if width < 1 || rows < 1 || len(buf) != rows*step {
		panic("basis batch shape")
	}
	n := p.N()
	workers := min(rows*n/768, runtime.GOMAXPROCS(0))
	var wg sync.WaitGroup
	if workers <= rows || n < 2048 {
		for j := range rows {
			wg.Add(1)
			go func() {
				defer wg.Done()
				v := buf[j*step : (j+1)*step]
				if forward {
					p.Forward(v, width)
				} else {
					p.Solve(v, width)
				}
			}()
		}
	} else {
		// Make at most two tasks per hardware thread when the rows are long.
		target := max(768, (n*rows+2*workers-1)/(2*workers))
		lo := 0
		for _, hi := range p.cuts {
			if hi-lo < target && hi != n {
				continue
			}
			job := p.order[lo:hi]
			lo = hi
			for j := range rows {
				wg.Add(1)
				go func() {
					defer wg.Done()
					v := buf[j*step : (j+1)*step]
					for k := range job {
						if forward {
							k = len(job) - 1 - k
						}
						i := job[k]
						x := v[i*width : (i+1)*width]
						for t, a := range p.rows[i] {
							if a < 0 {
								continue
							}
							y := v[a*width : (a+1)*width]
							var c uint64
							if (t < 2) != forward {
								for u := range x {
									x[u], c = bits.Sub64(x[u], y[u], c)
								}
							} else {
								for u := range x {
									x[u], c = bits.Add64(x[u], y[u], c)
								}
							}
						}
					}
				}()
			}
		}
	}
	wg.Wait()
}

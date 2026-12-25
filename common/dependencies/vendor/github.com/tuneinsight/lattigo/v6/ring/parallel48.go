package ring

import (
	"runtime"
	"sync"
)

// ParallelResidues48 joins all independent residue or block operations before returning.
func ParallelResidues48(n int, f func(int)) {
	workers := min(n, runtime.GOMAXPROCS(0))
	if workers < 2 {
		for i := 0; i < n; i++ {
			f(i)
		}
		return
	}
	var wg sync.WaitGroup
	wg.Add(workers - 1)
	for w := 1; w < workers; w++ {
		go func(w int) {
			defer wg.Done()
			for i := w; i < n; i += workers {
				f(i)
			}
		}(w)
	}
	for i := 0; i < n; i += workers {
		f(i)
	}
	wg.Wait()
}
func parallelBlocks48(n int, f func(int, int)) {
	parts := min(24, n/2048)
	if parts < 2 || n%8 != 0 {
		f(0, n)
		return
	}
	units := n / 8
	ParallelResidues48(parts, func(i int) { f(8*(units*i/parts), 8*(units*(i+1)/parts)) })
}

package comparison

import (
	"encoding/json"
	"math"
	"runtime"

	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"github.com/tuneinsight/lattigo/v6/ring"
	"github.com/tuneinsight/lattigo/v6/utils/sampling"
	"research.local/rsbs/internal/measure"
)

// Each row reports one actual ciphertext level. The largest requested level
// is the full library configuration. Smaller levels approximate the subset
// profile without adding a single modulus or constructing a different key.
type PrimitiveRow struct {
	Level      int
	LogQ, LogP float64
	Rotation   int
	Trials     []Costs
}
type PrimitiveReport struct {
	Config           Configuration
	Threads          int
	InputHash, KeyID string
	Offline          Costs
	Rows             []PrimitiveRow
	Verified         bool
	PeakRSSBytes     int64
}

func levels(qs []uint64) []int {
	sum := make([]float64, len(qs))
	var t float64
	for i, q := range qs {
		t += math.Log2(float64(q))
		sum[i] = t
	}
	var rows []int
	for _, x := range []float64{92, 246, 852, 1022, t} {
		target := 1
		for k := 2; k < len(qs); k++ {
			if math.Abs(sum[k]-x) < math.Abs(sum[target]-x) {
				target = k
			}
		}
		if len(rows) == 0 || target != rows[len(rows)-1] {
			rows = append(rows, target)
		}
	}
	return rows
}
func (x *Experiment) operations(l int, initial *rlwe.Ciphertext, rotation, reps int) PrimitiveRow {
	p := x.Params.BootstrappingParameters
	e := x.Eval.Evaluator
	ct := initial.CopyNew()
	ct.Resize(1, l)
	other, err := e.AddNew(ct, ct)
	must(err)
	r := p.RingQ().AtLevel(l)
	row := PrimitiveRow{Level: l, LogP: p.LogP(), Rotation: rotation}
	for _, q := range p.Q()[:l+1] {
		row.LogQ += math.Log2(float64(q))
	}
	rng, err := sampling.NewPRNG()
	must(err)
	uniform := ring.NewUniformSampler(rng, r)
	noise, err := ring.NewSampler(rng, r, p.Xe(), false)
	must(err)
	ternary, err := ring.NewSampler(rng, r, p.Xs(), false)
	must(err)
	a, b, c, tmp := r.NewPoly(), r.NewPoly(), r.NewPoly(), r.NewPoly()
	r.INTT(ct.Value[0], a)
	r.INTT(other.Value[1], b)
	s0, s1 := r.NewPoly(), r.NewPoly()
	r.NTT(a, s0)
	r.NTT(b, s1)
	require(r.Equal(s0, ct.Value[0]) && r.Equal(s1, other.Value[1]), "NTT round trip")
	for i := -1; i < reps; i++ {
		var cost Costs
		now := measure.Now()
		uniform.Read(tmp)
		cost.log("uniform", now, 0)
		now = measure.Now()
		noise.Read(tmp)
		cost.log("error_sample", now, 0)
		now = measure.Now()
		ternary.Read(tmp)
		cost.log("secret_distribution_sample", now, 0)
		now = measure.Now()
		r.NTT(a, tmp)
		cost.log("ntt", now, 0)
		require(r.Equal(tmp, s0), "NTT")
		now = measure.Now()
		r.INTT(tmp, c)
		cost.log("intt", now, 0)
		require(r.Equal(c, a), "INTT")
		now = measure.Now()
		r.MulCoeffsBarrett(s0, s1, c)
		cost.log("pointwise", now, 0)
		now = measure.Now()
		r.NTT(a, s0)
		r.NTT(b, s1)
		r.MulCoeffsBarrett(s0, s1, tmp)
		r.INTT(tmp, tmp)
		cost.log("ring_product_from_coefficients", now, 0)
		r.INTT(c, c)
		require(r.Equal(c, tmp), "coefficient product")
		now = measure.Now()
		sum, err := e.AddNew(ct, ct)
		must(err)
		cost.log("add", now, 0)
		require(sum.Equal(other), "addition")
		now = measure.Now()
		rot, err := e.RotateNew(ct, rotation)
		must(err)
		cost.log("rotate", now, 0)
		require(rot.Level() == l && rot.Degree() == 1, "rotation")
		now = measure.Now()
		mul, err := e.MulNew(ct, other)
		must(err)
		cost.log("raw_product", now, 0)
		now = measure.Now()
		relin, err := e.RelinearizeNew(mul)
		must(err)
		cost.log("relinearize_product", now, 0)
		now = measure.Now()
		fused, err := e.MulRelinNew(ct, other)
		must(err)
		cost.log("mul_relin", now, 0)
		require(fused.Equal(relin), "relinearized product")
		now = measure.Now()
		square, err := e.MulNew(ct, ct)
		must(err)
		cost.log("raw_square", now, 0)
		now = measure.Now()
		sq, err := e.RelinearizeNew(square)
		must(err)
		cost.log("relinearize_square", now, 0)
		now = measure.Now()
		sqf, err := e.MulRelinNew(ct, ct)
		must(err)
		cost.log("square_relin", now, 0)
		require(sq.Equal(sqf), "relinearized square")
		now = measure.Now()
		must(e.Rescale(sqf, sqf))
		cost.log("rescale", now, 0)
		require(sqf.Level() == l-1, "rescale")
		if i >= 0 {
			row.Trials = append(row.Trials, cost)
		}
	}
	return row
}
func Primitives(name, base, fast, path string, reps int, enc *json.Encoder) {
	require(reps >= 1 && reps <= 10, "primitive count")
	var s Set
	in := LoadInput(path)
	r := PrimitiveReport{Threads: runtime.GOMAXPROCS(0), InputHash: in.ID}
	s.Open(name, base, fast, false, &r.Offline)
	x := s.Scenario(0, false, in, false, &r.Offline)
	x.Init(&s, &r.Offline)
	p := x.Params.BootstrappingParameters
	r.Config = x.Layout
	r.KeyID = s.ID
	t := measure.Now()
	a, _, _, err := x.Eval.PackAndSwitchN1ToN2([]rlwe.Ciphertext{*x.CT.CopyNew()})
	must(err)
	v, _, err := x.Eval.ScaleDown(&a[0])
	must(err)
	initial, err := x.Eval.ModUp(v)
	must(err)
	require(initial.Level() == p.MaxLevel(), "bootstrap keys")
	r.Offline.log("prepare_modup_input", t, 0)
	rot := 1
	for ; rot < p.N()/2; rot++ {
		if _, ok := s.Bootstrap.GaloisKeys[p.GaloisElementForRotation(rot)]; ok {
			break
		}
	}
	require(rot < p.N()/2, "no stored rotation")
	for _, l := range levels(p.Q()) {
		r.Rows = append(r.Rows, x.operations(l, initial, rot, reps))
	}
	r.Verified = true
	r.PeakRSSBytes = measure.PeakRSS()
	must(enc.Encode(r))
}

// Two consecutive bootstraps linked by z^2+0.05. API timing runs
// separately from the breakdown, which must agree coefficient for coefficient.
package comparison

import (
	"encoding/binary"
	"encoding/json"
	"fmt"
	b "github.com/tuneinsight/lattigo/v6/circuits/ckks/bootstrapping"
	"github.com/tuneinsight/lattigo/v6/circuits/ckks/mod1"
	"github.com/tuneinsight/lattigo/v6/circuits/ckks/polynomial"
	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"github.com/tuneinsight/lattigo/v6/schemes/ckks"
	"math"
	"math/cmplx"
	"os"
	"path/filepath"
	"research.local/rsbs/internal/measure"
	"runtime"
)

type Input struct {
	Messages []complex128
	ID       string
}

func LoadInput(path string) Input {
	d, err := os.ReadFile(path)
	must(err)
	require(len(d) == 32412*16 || len(d) == 20832*16 || len(d) == 16384*16, "unexpected message size")
	vals := make([]complex128, len(d)/16)
	f := func(i int) float64 { return math.Float64frombits(binary.LittleEndian.Uint64(d[i:])) }
	for i := range vals {
		vals[i] = complex(f(i*16), f(i*16+8))
		require(cmplx.Abs(vals[i]) < .5, "unexpected amplitude")
	}
	return Input{vals, hash(d)}
}

type Experiment struct {
	Imag             *b.Evaluator
	Params           b.Parameters
	Layout           Configuration
	CT               *rlwe.Ciphertext
	Values, Constant []complex128
	Active           int
	Eval             *b.Evaluator
	Basic            *ckks.Evaluator
	Encoder          *ckks.Encoder
}

func (s *Set) Scenario(layout int, fill bool, in Input, create bool, cost *Costs) Experiment {
	p := s.BP[layout]
	d := s.Layouts[layout]
	rp := p.ResidualParameters
	require(p.IterationsParameters == nil && rp.PrecisionMode() != ckks.PREC128 && p.BootstrappingParameters.N() == rp.N(), "unsupported staged evaluator")
	n := 1 << d.LogSlots
	active := len(in.Messages)
	if fill {
		active = n
	}
	require(n >= active, "slot capacity")
	v, offset := make([]complex128, n), make([]complex128, n)
	for i := 0; i < active; i++ {
		v[i] = in.Messages[i%len(in.Messages)]
		offset[i] = .05
	}
	path := filepath.Join(s.path, fmt.Sprintf("%s-%s-%d-%d.ct", s.ID, in.ID[:16], n, active))
	start := measure.Now()
	enc := ckks.NewEncoder(rp)
	cost.log("encoder_build", start, 0)
	ct := new(rlwe.Ciphertext)
	if exists(path) {
		start = measure.Now()
		size := read(path, ct)
		cost.log("ct_read", start, size)
	} else {
		require(create, "missing input")
		start = measure.Now()
		pt := ckks.NewPlaintext(rp, 0)
		pt.LogDimensions.Cols = d.LogSlots
		must(enc.Encode(v, pt))
		cost.log("encode", start, 0)
		start = measure.Now()
		e := rlwe.NewEncryptor(rp, s.Public)
		cost.log("encryptor_build", start, 0)
		start = measure.Now()
		var err error
		ct, err = e.EncryptNew(pt)
		must(err)
		cost.log("encrypt", start, 0)
		start = measure.Now()
		size := keep(path, ct)
		cost.log("ct_save", start, size)
	}
	require(ct.Level() == 0 && ct.Slots() == n && ct.Degree() == 1, "input metadata")
	return Experiment{Params: p, Layout: d, CT: ct, Encoder: enc, Values: v, Active: active, Constant: offset}
}
func (x *Experiment) Init(s *Set, c *Costs) {
	t := measure.Now()
	e, err := b.NewEvaluator(x.Params, s.Bootstrap)
	must(err)
	c.log("bootstrap_evaluator_build", t, 0)
	x.Eval = e
	t = measure.Now()
	params := e.BootstrappingParameters
	aux := ckks.NewEvaluator(params, s.Bootstrap)
	x.Imag = &b.Evaluator{Parameters: e.Parameters, Evaluator: aux, Mod1Evaluator: mod1.NewEvaluator(aux, polynomial.NewEvaluator(params, aux), e.Mod1Parameters)}
	c.log("imag_evaluator_build", t, 0)
	t = measure.Now()
	x.Basic = ckks.NewEvaluator(x.Params.ResidualParameters, rlwe.NewMemEvaluationKeySet(s.Relinearize))
	c.log("residual_evaluator_build", t, 0)
}
func (x *Experiment) ControlStage(ct *rlwe.Ciphertext, c *Costs) *rlwe.Ciphertext {
	ev := x.Eval
	t := measure.Now()
	a, p1, p2, err := ev.PackAndSwitchN1ToN2([]rlwe.Ciphertext{*ct})
	must(err)
	c.log("pack", t, 0)
	require(len(a) == 1, "input count")
	t = measure.Now()
	v, _, err := ev.ScaleDown(&a[0])
	must(err)
	c.log("scale_down", t, 0)
	t = measure.Now()
	v, err = ev.ModUp(v)
	must(err)
	c.log("mod_up", t, 0)
	t = measure.Now()
	re, im, err := ev.CoeffsToSlots(v)
	must(err)
	c.log("coeffs_to_slots", t, 0)
	t = measure.Now()
	if im == nil {
		re, err = ev.EvalMod(re)
		must(err)
		c.log("evalmod_first", t, 0)
	} else {
		var ie error
		done := make(chan struct{})
		go func() { defer close(done); im, ie = x.Imag.EvalMod(im) }()
		re, err = ev.EvalMod(re)
		<-done
		must(err)
		must(ie)
		c.log("evalmod_concurrent", t, 0)
	}
	t = measure.Now()
	v, err = ev.SlotsToCoeffs(re, im)
	must(err)
	c.log("slots_to_coeffs", t, 0)
	t = measure.Now()
	a[0] = *v
	a, err = ev.UnpackAndSwitchN2ToN1(a, p1, p2)
	must(err)
	a[0].Scale = x.Params.ResidualParameters.DefaultScale()
	c.log("unpack", t, 0)
	return &a[0]
}

type Trial struct {
	Staged                            bool
	Repetition                        int
	Bootstrap1, SquareAdd, Bootstrap2 measure.Duration
	Steps1, Steps2, Arithmetic        Costs
}
type outputs struct{ first, mid, last *rlwe.Ciphertext }

func (x *Experiment) run(profile bool, rep int) (outputs, Trial) {
	tr := Trial{Staged: profile, Repetition: rep}
	boot := func(ct *rlwe.Ciphertext, c *Costs) *rlwe.Ciphertext {
		if profile {
			return x.ControlStage(ct, c)
		}
		v, err := x.Eval.Bootstrap(ct)
		must(err)
		return v
	}
	input := x.CT.CopyNew()
	t := measure.Now()
	a := boot(input, &tr.Steps1)
	tr.Bootstrap1 = t.Elapsed()
	require(a.Level() == x.Layout.OutputLevel && a.Slots() == len(x.Values), "first output")
	t = measure.Now()
	var u measure.Stamp
	if profile {
		u = measure.Now()
	}
	v, err := x.Basic.MulRelinNew(a, a)
	must(err)
	if profile {
		tr.Arithmetic.log("mul_relin", u, 0)
		u = measure.Now()
	}
	must(x.Basic.Rescale(v, v))
	if profile {
		tr.Arithmetic.log("rescale", u, 0)
		u = measure.Now()
	}
	must(x.Basic.Add(v, x.Constant, v))
	if profile {
		tr.Arithmetic.log("add_active", u, 0)
		u = measure.Now()
	}
	// The highest residual prime need not equal the default scale. A
	// raw level drop would carry its ratio error into the next ModUp.
	must(x.Basic.SetScale(v, x.Params.ResidualParameters.DefaultScale()))
	if profile {
		tr.Arithmetic.log("set_scale", u, 0)
		u = measure.Now()
	}
	x.Basic.DropLevel(v, v.Level())
	if profile {
		tr.Arithmetic.log("drop_to_boundary", u, 0)
	}
	tr.SquareAdd = t.Elapsed()
	input = v.CopyNew()
	t = measure.Now()
	b := boot(input, &tr.Steps2)
	tr.Bootstrap2 = t.Elapsed()
	require(b.Level() == x.Layout.OutputLevel && b.Slots() == len(x.Values), "second output")
	return outputs{a, v, b}, tr
}
func (o outputs) equal(p outputs) bool {
	return o.first.Equal(p.first) && o.mid.Equal(p.mid) && o.last.Equal(p.last)
}

type Precision struct {
	Label                      string
	Max, RMS, MinBits, RMSBits float64
}

func ControlPrecision(name string, a, b []complex128, n int) Precision {
	var hi, sum float64
	require(n > 0 && n <= len(a) && n <= len(b), "error sample")
	for i := 0; i < n; i++ {
		v := cmplx.Abs(a[i] - b[i])
		sum += v * v
		hi = math.Max(hi, v)
	}
	rms := math.Sqrt(sum / float64(n))
	require(hi > 0 && !math.IsInf(hi, 0) && !math.IsNaN(rms), "invalid measured precision")
	return Precision{name, hi, rms, -math.Log2(hi), -math.Log2(rms)}
}
func (x *Experiment) diagnose(s *Set, o outputs) []Precision {
	dec := rlwe.NewDecryptor(x.Params.ResidualParameters, s.Main)
	decode := func(ct *rlwe.Ciphertext) []complex128 {
		v := make([]complex128, len(x.Values))
		must(x.Encoder.Decode(dec.DecryptNew(ct), v))
		return v
	}
	ideal := func(a []complex128) []complex128 {
		r := make([]complex128, len(a))
		for i, z := range a {
			r[i] = z*z + x.Constant[i]
		}
		return r
	}
	x0, x1, y, z := decode(x.CT), decode(o.first), decode(o.mid), decode(o.last)
	r := ideal(x.Values)
	n := x.Active
	return []Precision{ControlPrecision("input", x0, x.Values, n), ControlPrecision("bootstrap_1_local", x1, x0, n), ControlPrecision("bootstrap_1_total", x1, x.Values, n),
		ControlPrecision("square_add_local", y, ideal(x1), n), ControlPrecision("square_add_total", y, r, n), ControlPrecision("bootstrap_2_local", z, y, n), ControlPrecision("bootstrap_2_total", z, r, n)}
}

type Report struct {
	Name, KeyID, InputHash           string
	Config                           Configuration
	Threads, Active, UnionGaloisKeys int
	PeakRSSBytes                     int64
	Offline                          Costs
	Precision                        []Precision
	Warmup                           *Trial
	Trials                           []Trial
	APIMatched, Verified             bool
	MinBitsRequired                  float64
}

func Execute(name, base, fast, path, scenario string, create bool, reps int, out *json.Encoder) {
	in := LoadInput(path)
	var s Set
	var setup Costs
	s.Open(name, base, fast, create, &setup)
	for i, target := range []string{"same", "sparse", "capacity"} {
		if scenario != "all" && scenario != target {
			continue
		}
		r := Report{Name: target, KeyID: s.ID, InputHash: in.ID, Threads: runtime.GOMAXPROCS(0), UnionGaloisKeys: len(s.Bootstrap.GaloisKeys)}
		r.Offline, setup = setup, nil
		x := s.Scenario(i%2, i == 2, in, create, &r.Offline)
		r.Config = x.Layout
		r.Active = x.Active
		if reps > 0 {
			x.Init(&s, &r.Offline)
			ref, t := x.run(false, -1)
			r.Warmup = &t
			for rep := 0; rep < reps; rep++ {
				for j := 0; j < 2; j++ {
					v, trial := x.run((j+rep)%2 == 1, rep)
					start := measure.Now()
					require(v.equal(ref), "bootstrap API mismatch")
					r.Offline.log("coefficient_comparison", start, 0)
					r.Trials = append(r.Trials, trial)
				}
			}
			start := measure.Now()
			r.Precision = x.diagnose(&s, ref)
			r.Offline.log("decrypt_and_measure", start, 0)
			r.APIMatched = true
			r.MinBitsRequired = 8
			r.Verified = true
			for _, q := range r.Precision {
				r.Verified = r.Verified && q.MinBits >= r.MinBitsRequired
			}
		}
		r.PeakRSSBytes = measure.PeakRSS()
		must(out.Encode(r))
		if reps > 0 {
			require(r.Verified, "functional sanity failure. See precision log")
		}
	}
}

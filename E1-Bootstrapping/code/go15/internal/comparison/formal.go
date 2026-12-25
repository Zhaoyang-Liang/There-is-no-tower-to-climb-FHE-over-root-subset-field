// Timing and private post-run checks for one ciphertext with a frozen staged evaluator.
package comparison

import (
	"encoding/binary"
	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"math"
	"os"
	"research.local/rsbs/internal/measure"
	"runtime"
	"time"
)

func (s *Set) InputAt(path string, in Input, create bool, costs *Costs) Experiment {
	c := *s
	if path != "" {
		c.path = path
	}
	return c.Scenario(0, false, in, create, costs)
}
func ciphertextDigest(ct *rlwe.Ciphertext) string {
	b, err := ct.MarshalBinary()
	must(err)
	return hash(b)
}
func (x *Experiment) CTDigest() string { return ciphertextDigest(x.CT) }
func (x *Experiment) DecodeActive(s *Set, ct *rlwe.Ciphertext) []complex128 {
	d := rlwe.NewDecryptor(x.Params.ResidualParameters, s.Main)
	v := make([]complex128, len(x.Values))
	must(x.Encoder.Decode(d.DecryptNew(ct), v))
	return v[:x.Active]
}
func saveValues(path string, v []complex128) string {
	b := make([]byte, len(v)*16)
	for i, z := range v {
		binary.LittleEndian.PutUint64(b[16*i:], math.Float64bits(real(z)))
		binary.LittleEndian.PutUint64(b[16*i+8:], math.Float64bits(imag(z)))
	}
	f, e := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	must(e)
	_, e = f.Write(b)
	must(e)
	must(f.Close())
	return hash(b)
}
func (x *Experiment) Formal(s *Set, rep int, path string, setup Costs) map[string]any {
	before := x.CTDigest()
	x.Init(s, &setup)
	runtime.GC()
	start := time.Now().UTC()
	o, tr := x.run(true, rep)
	stop := time.Now().UTC()
	peak := measure.PeakRSS()
	require(x.CTDigest() == before, "input changed")
	h := []string{}
	d := []string{}
	for j, c := range []*rlwe.Ciphertext{x.CT, o.first, o.mid, o.last} {
		h = append(h, ciphertextDigest(c))
		v := x.DecodeActive(s, c)
		d = append(d, saveValues(path+"-"+[]string{"x", "a", "b", "y"}[j]+".c128", v))
	}
	return map[string]any{"configuration": x.Layout,
		"levels":     []int{x.CT.Level(), o.first.Level(), o.mid.Level(), o.last.Level()},
		"scales":     []float64{x.CT.Scale.Float64(), o.first.Scale.Float64(), o.mid.Scale.Float64(), o.last.Scale.Float64()},
		"residual_q": x.Params.ResidualParameters.Q(), "evalmod": x.Params.Mod1ParametersLiteral, "active_slots": x.Active, "key": s.ID, "round": rep,
		"start_utc": start, "stop_utc": stop, "peak_rss_bytes": peak, "gomaxprocs": runtime.GOMAXPROCS(0),
		"trial": tr, "checkpoints": h, "decoded_hashes": d, "setup": setup, "accuracy": x.diagnose(s, o)}
}

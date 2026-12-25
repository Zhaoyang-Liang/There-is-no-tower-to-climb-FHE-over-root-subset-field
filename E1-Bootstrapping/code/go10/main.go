package main

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"github.com/tuneinsight/lattigo/v6/utils/sampling"
	"math"
	"os"
	cp "research.local/rsbs/internal/comparison"
	"research.local/rsbs/internal/measure"
	"runtime"
)

func must(e error) {
	if e != nil {
		panic(e)
	}
}
func result(path string, obj any) {
	f, e := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	must(e)
	enc := json.NewEncoder(f)
	enc.SetIndent("", "  ")
	must(enc.Encode(obj))
	must(f.Close())
}

// Research benchmark only, no production data.
func streams(label string) {
	seed := os.Getenv("SEED")
	if seed != "10" && (len(seed) != 1 || seed[0] < '1' || seed[0] > '9') {
		panic("missing benchmark seed")
	}
	key := sha256.Sum256([]byte("five-v1/" + os.Getenv("CASE") + "/" + seed + "/" + label))
	reader, e := sampling.NewKeyedPRNG(key[:])
	must(e)
	rand.Reader = reader
}
func generate(name string) bool {
	if os.Args[2] != "keys" {
		return false
	}
	streams("keygen-context")
	cp.BenchmarkStream = streams
	var s cp.Set
	var init cp.Costs
	s.Open(name, "fixtures", "fixtures", true, &init)
	result("keys.json", map[string]any{"setup": init, "storage": cp.Storage, "public_hash": s.ID})
	return true
}
func main() {
	profile, id := os.Args[1], "measured.json"
	if generate(profile) {
		return
	}
	streams("run")
	if profile != "depth35" && profile != "wide16" && profile != "euro10" {
		panic("profile")
	}
	if _, e := os.Stat(id); !os.IsNotExist(e) {
		panic("new trial name required")
	}
	var s cp.Set
	var init, steps cp.Costs
	truth := cp.LoadInput("input.c128")
	in := truth
	bp, cfg, e := cp.Build(profile, 0)
	must(e)
	if cfg.OutputLevel != 10 || cfg.LogQP > 1722.09 {
		panic("budget or depth")
	}
	p := bp.BootstrappingParameters
	groups := []float64{}
	for i, z := range p.Q() {
		j := i / p.PCount()
		if j == len(groups) {
			groups = append(groups, 0)
		}
		groups[j] += math.Log2(float64(z))
	}
	fmt.Println("config", cfg, groups)
	if os.Getenv("PLAN") != "" {
		return
	}
	// The 46-bit diagnostic always uses the existing, paused-run fixture.
	s.Open(profile, "fixtures", "fixtures", false, &init)
	streams("encryption")
	x := s.Scenario(0, false, in, true, &init)
	x.Init(&s, &init)
	rp := x.Params.ResidualParameters
	dec := rlwe.NewDecryptor(rp, s.Main)
	decode := func(ct *rlwe.Ciphertext) []complex128 {
		u := make([]complex128, len(x.Values))
		must(x.Encoder.Decode(dec.DecryptNew(ct), u))
		return u[:x.Active]
	}
	runtime.GC()
	input := x.CT.CopyNew()
	t := measure.Now()
	out := x.ControlStage(input, &steps)
	elapsed := t.Elapsed()
	if out.Level() != 10 || out.Slots() != 32768 {
		panic("output level or slots")
	}
	a, b := decode(x.CT), decode(out)
	accuracy := func(label string, v, w []complex128) cp.Precision { return cp.ControlPrecision(label, v, w, x.Active) }
	precision := accuracy("output vs ideal", b, truth.Messages)
	data := map[string]any{"storage": cp.Storage, "public_hash": s.ID, "configuration": cfg, "active_slots": x.Active, "steps": steps, "elapsed": elapsed, "setup": init, "accuracy": precision, "local": accuracy("output vs input", b, a), "input": accuracy("input vs ideal", a, truth.Messages), "input_encoding": accuracy("input vs supplied vector", a, in.Messages), "peak_rss": measure.PeakRSS(), "gomaxprocs": runtime.GOMAXPROCS(0), "input_hash": in.ID, "logQ_groups": groups, "output_scale": math.Log2(out.Scale.Float64())}
	fmt.Println("boot", precision, elapsed)
	if math.IsNaN(precision.MinBits) || precision.MinBits <= 0 {
		data["accepted"] = false
		result(id, data)
		return
	}
	result(id, data)
}

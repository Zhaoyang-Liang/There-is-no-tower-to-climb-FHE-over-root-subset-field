// Seeded public test fixtures only. No production keys.
package main

import (
	"bytes"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"github.com/tuneinsight/lattigo/v6/ring"
	"github.com/tuneinsight/lattigo/v6/schemes/ckks"
	"github.com/tuneinsight/lattigo/v6/utils/sampling"
	"math"
	"math/cmplx"
	"os"
	cp "research.local/rsbs/internal/comparison"
	tm "research.local/rsbs/internal/measure"
	"runtime"
)

func must(e error) {
	if e != nil {
		panic(e)
	}
}
func guard(v bool) {
	if !v {
		panic("inconsistent parameters/output")
	}
}
func stream(s string) {
	k := sha256.Sum256([]byte("five-v1/ck10/" + os.Getenv("SEED") + "/" + s))
	g, e := sampling.NewKeyedPRNG(k[:])
	must(e)
	rand.Reader = g
}
func main() {
	const S = 32412
	stream("keygen")
	full, c, e := cp.Build("depth35", 0)
	must(e)
	p := full.ResidualParameters
	guard(p.MaxLevel() == 10 && p.N() == 65536 && p.XsHammingWeight() == 128 && c.EphemeralWeight == 0 && c.LogScale == 35 && math.Abs(c.LogQP-1705) < .01 && p.Xe().(ring.DiscreteGaussian).Sigma == 3.2 && fmt.Sprint(runtime.GOMAXPROCS(0)) == os.Getenv("WORKERS"))
	data, e := os.ReadFile("active/input.c128")
	must(e)
	x := make([]complex128, p.MaxSlots())
	y := make([]complex128, len(x))
	guard(len(data) == S*16)
	must(binary.Read(bytes.NewReader(data), binary.LittleEndian, x[:S]))
	for i := 0; i < S; i++ {
		y[i] = x[(i+1)%S]
	}
	if os.Args[1] == "keys" {
		stream("basic/sk")
		sk := rlwe.NewKeyGenerator(p).GenSecretKeyNew()
		stream("basic/pk")
		pk := rlwe.NewKeyGenerator(p).GenPublicKeyNew(sk)
		stream("basic/rlk")
		rlk := rlwe.NewKeyGenerator(p).GenRelinearizationKeyNew(sk)
		for name, k := range map[string]interface{ MarshalBinary() ([]byte, error) }{"sk": sk, "pk": pk, "rlk": rlk} {
			buf, e := k.MarshalBinary()
			must(e)
			must(os.WriteFile("active/"+name, buf, 0600))
		}
		return
	}
	guard(os.Args[1] == "run")
	sk := new(rlwe.SecretKey)
	pk := new(rlwe.PublicKey)
	rlk := new(rlwe.RelinearizationKey)
	for name, k := range map[string]interface{ UnmarshalBinary([]byte) error }{"sk": sk, "pk": pk, "rlk": rlk} {
		buf, e := os.ReadFile("active/" + name)
		must(e)
		must(k.UnmarshalBinary(buf))
	}
	enc := ckks.NewEncoder(p)
	stream("basic-encrypt")
	en := rlwe.NewEncryptor(p, pk)
	de := rlwe.NewDecryptor(p, sk)
	ev := ckks.NewEvaluator(p, rlwe.NewMemEvaluationKeySet(rlk))
	reports := []any{}
	for _, l := range []int{10, 5, 1} {
		times := map[string]tm.Duration{}
		t := tm.Now()
		px := ckks.NewPlaintext(p, l)
		must(enc.Encode(x, px))
		times["Encode"] = t.Elapsed()
		t = tm.Now()
		cx, e := en.EncryptNew(px)
		must(e)
		times["Encrypt"] = t.Elapsed()
		t = tm.Now()
		out := de.DecryptNew(cx)
		times["Decrypt"] = t.Elapsed()
		t = tm.Now()
		decoded := make([]complex128, len(x))
		must(enc.Decode(out, decoded))
		times["Decode"] = t.Elapsed()
		py := ckks.NewPlaintext(p, l)
		must(enc.Encode(y, py))
		cy, e := en.EncryptNew(py)
		must(e)
		t = tm.Now()
		add, e := ev.AddNew(cx, cy)
		must(e)
		times["Add"] = t.Elapsed()
		t = tm.Now()
		plain, e := ev.MulNew(cx, py)
		must(e)
		times["MulPlain"] = t.Elapsed()
		a := tm.Now()
		raw, e := ev.MulNew(cx, cy)
		must(e)
		b := tm.Now()
		rl, e := ev.RelinearizeNew(raw)
		must(e)
		d := tm.Now()
		must(ev.Rescale(rl, rl))
		end := tm.Now()
		times["Mul"] = a.Until(b)
		times["Relin"] = b.Until(d)
		times["Rescale"] = d.Until(end)
		times["Total"] = a.Until(end)
		guard(rl.Level() == l-1 && rl.Degree() == 1 && raw.Degree() == 2 && add.Level() == l && plain.Level() == l)
		bits := map[string]float64{}
		check := func(label string, z []complex128) {
			peak := 0.
			for i, v := range z[:S] {
				want := x[i] * y[i]
				switch label {
				case "input":
					want = x[i]
				case "rhs":
					want = y[i]
				case "add":
					want = x[i] + y[i]
				}
				peak = math.Max(peak, cmplx.Abs(v-want))
			}
			guard(!math.IsNaN(peak) && peak > 0)
			bits[label] = -math.Log2(peak)
		}
		check("input", decoded)
		for _, v := range []struct {
			name string
			ct   *rlwe.Ciphertext
		}{{"rhs", cy}, {"add", add}, {"plain", plain}, {"raw", raw}, {"product", rl}} {
			z := make([]complex128, len(x))
			must(enc.Decode(de.DecryptNew(v.ct), z))
			check(v.name, z)
		}
		reports = append(reports, map[string]any{"level": l, "logq": math.Log2(float64(p.Q()[0])) + func() float64 {
			s := 0.
			for _, q := range p.Q()[1 : l+1] {
				s += math.Log2(float64(q))
			}
			return s
		}(), "out_level": rl.Level(), "out_logscale": math.Log2(rl.Scale.Float64()), "bits": bits, "times": times})
	}
	must(json.NewEncoder(os.Stdout).Encode(map[string]any{"config": c, "slots": S, "vector": fmt.Sprintf("%x", sha256.Sum256(data)), "rows": reports, "peak_bytes": tm.PeakRSS()}))
}

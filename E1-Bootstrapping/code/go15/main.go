package main

import (
	"crypto/rand"
	"crypto/sha256"
	"encoding/json"
	"github.com/tuneinsight/lattigo/v6/utils/sampling"
	"strconv"

	"os"
	cp "research.local/rsbs/internal/comparison"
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
	name := os.Args[1]
	if generate(name) {
		return
	}
	streams("run")
	var s cp.Set
	var init cp.Costs
	s.Open(name, "fixtures", "fixtures", false, &init)
	in := cp.LoadInput("input.c128")
	streams("encryption")
	x := s.InputAt("fixtures", in, true, &init)
	rep, e := strconv.Atoi(os.Getenv("SEED"))
	must(e)
	a := x.Formal(&s, rep, "decoded", init)
	a["vector"] = in.ID
	a["storage"] = cp.Storage
	a["public_hash"] = s.ID
	result("measured.json", a)
}

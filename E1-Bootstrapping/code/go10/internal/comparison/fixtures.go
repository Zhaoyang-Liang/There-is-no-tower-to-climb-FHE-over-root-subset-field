// Test-only deterministic benchmark. Never use these keys for real data.
package comparison

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	b "github.com/tuneinsight/lattigo/v6/circuits/ckks/bootstrapping"
	"github.com/tuneinsight/lattigo/v6/core/rlwe"
	"io"
	"os"
	"path/filepath"
	"research.local/rsbs/internal/measure"
	"slices"
)

type Set struct {
	Main        *rlwe.SecretKey
	Public      *rlwe.PublicKey
	Relinearize *rlwe.RelinearizationKey
	Bootstrap   *b.EvaluationKeys
	ID          string
	Layouts     []Configuration
	BP          []b.Parameters
	path        string
}
type Cost struct {
	Stage string
	measure.Duration
	Bytes int64
}
type Costs []Cost

func (c *Costs) log(stage string, start measure.Stamp, bytes int64) {
	*c = append(*c, Cost{stage, start.Elapsed(), bytes})
}
func must(err error) {
	if err != nil {
		panic(err)
	}
}
func require(ok bool, why string) {
	if !ok {
		panic(why)
	}
}
func exists(p string) bool {
	_, err := os.Stat(p)
	if os.IsNotExist(err) {
		return false
	}
	must(err)
	return true
}

var Storage Costs

func keep(p string, v io.WriterTo) int64 {
	require(!exists(p), "duplicate")
	a := measure.Now()
	var buf bytes.Buffer
	if sized, ok := v.(interface{ BinarySize() int }); ok {
		buf.Grow(sized.BinarySize())
	}
	n, e := v.WriteTo(&buf)
	must(e)
	require(int64(buf.Len()) == n, "serialize size")
	Storage.log(filepath.Base(p)+"_serialize", a, n)
	a = measure.Now()
	f, e := os.OpenFile(p, os.O_CREATE|os.O_WRONLY|os.O_EXCL, 0600)
	must(e)
	count, e := buf.WriteTo(f)
	must(e)
	must(f.Sync())
	must(f.Close())
	require(count == n, "write size")
	Storage.log(filepath.Base(p)+"_disk_write_sync", a, n)
	return n
}
func read(p string, v io.ReaderFrom) int64 {
	a := measure.Now()
	st, e := os.Stat(p)
	must(e)
	require(st.Mode().IsRegular() && st.Mode().Perm()&0077 == 0, "permissions")
	raw, e := os.ReadFile(p)
	must(e)
	Storage.log(filepath.Base(p)+"_disk_read", a, int64(len(raw)))
	a = measure.Now()
	n, e := v.ReadFrom(bytes.NewReader(raw))
	must(e)
	require(n == st.Size(), "size")
	Storage.log(filepath.Base(p)+"_deserialize", a, n)
	return n
}
func privateRoot(p string) {
	must(os.MkdirAll(p, 0700))
	st, e := os.Lstat(p)
	must(e)
	require(st.Mode().IsDir() && st.Mode().Perm()&0077 == 0, "invalid fixture directory permissions")
}
func hash(bytes []byte) string { return fmt.Sprintf("%x", sha256.Sum256(bytes)) }

// Used only in the standalone deterministic benchmark.
var BenchmarkStream func(string)

func (s *Set) Open(name, base, fast string, create bool, c *Costs) {
	start := measure.Now()
	full, df, err := Build(name, 0)
	must(err)
	sparse, ds, err := Build(name, 12)
	must(err)
	s.Layouts = []Configuration{df, ds}
	s.BP = []b.Parameters{full, sparse}
	rp, bp := full.ResidualParameters, full.BootstrappingParameters
	require(bp.Equal(&sparse.BootstrappingParameters) && rp.Equal(&sparse.ResidualParameters), "different bases")
	cfg, err := full.MarshalBinary()
	must(err)
	sparseCfg, err := sparse.MarshalBinary()
	must(err)
	s.path = filepath.Join(base, name+"-"+hash(append(cfg, sparseCfg...))[:20])
	if create {
		privateRoot(s.path)
		privateRoot(fast)
	}
	kg := rlwe.NewKeyGenerator(rp)
	c.log("parameters_and_keygen_context", start, 0)
	material := func(label string, generate func(), save func() io.WriterTo, load io.ReaderFrom) {
		p := filepath.Join(s.path, label+".bin")
		t := measure.Now()
		if exists(p) {
			n := read(p, load)
			c.log(label+"_read", t, n)
			return
		}
		require(create, "fixture missing: "+p)
		if BenchmarkStream != nil {
			BenchmarkStream("keygen/" + label)
			kg = rlwe.NewKeyGenerator(rp)
		}
		generate()
		c.log(label+"_generate", t, 0)
		t = measure.Now()
		n := keep(p, save())
		c.log(label+"_save", t, n)
	}
	s.Main = new(rlwe.SecretKey)
	s.Public = new(rlwe.PublicKey)
	s.Relinearize = new(rlwe.RelinearizationKey)
	require(exists(filepath.Join(s.path, "sk.bin")) || (!exists(filepath.Join(s.path, "pk.bin")) && !exists(filepath.Join(s.path, "rlk.bin"))), "missing SK for existing keys")
	material("sk", func() { s.Main = kg.GenSecretKeyNew() }, func() io.WriterTo { return s.Main }, s.Main)
	material("pk", func() { s.Public = kg.GenPublicKeyNew(s.Main) }, func() io.WriterTo { return s.Public }, s.Public)
	material("rlk", func() { s.Relinearize = kg.GenRelinearizationKeyNew(s.Main) }, func() io.WriterTo { return s.Relinearize }, s.Relinearize)
	pkBytes, err := s.Public.MarshalBinary()
	must(err)
	s.ID = hash(pkBytes)[:24]
	big := filepath.Join(fast, filepath.Base(s.path)+"-"+s.ID+".bpk")
	_ = big
	start = measure.Now()
	if exists(big) {
		s.Bootstrap = new(b.EvaluationKeys)
		n := read(big, s.Bootstrap)
		c.log("bootstrap_keys_read", start, n)
	} else {
		require(create, "missing BPK")
		var lifted *rlwe.SecretKey
		if BenchmarkStream != nil {
			BenchmarkStream("keygen/bootstrap")
		}
		s.Bootstrap, lifted, err = full.GenEvaluationKeys(s.Main)
		must(err)
		c.log("bootstrap_keys_full_generate", start, 0)
		wanted := append(sparse.GaloisElements(bp), bp.GaloisElementForComplexConjugation())
		slices.Sort(wanted)
		wanted = slices.Compact(wanted)
		ext := make([]uint64, 0)
		for _, v := range wanted {
			if _, e := s.Bootstrap.GetGaloisKey(v); e != nil {
				ext = append(ext, v)
			}
		}
		if len(ext) > 0 {
			start = measure.Now()
			if BenchmarkStream != nil {
				BenchmarkStream("keygen/additional")
			}
			more := rlwe.NewKeyGenerator(bp).GenGaloisKeysNew(ext, lifted)
			for _, k := range more {
				s.Bootstrap.GaloisKeys[k.GaloisElement] = k
			}
			c.log(fmt.Sprintf("additional_sparse_galois_generate_%d", len(ext)), start, 0)
		}
		start = measure.Now()
		n := keep(big, s.Bootstrap)
		c.log("bootstrap_keys_union_save", start, n)
	}
	require(rp.XsHammingWeight() == 128 && bp.XsHammingWeight() == 128 && rp.N() == bp.N(), "wrong H128 parameters")
	require(full.EphemeralSecretWeight == 0 && sparse.EphemeralSecretWeight == 0, "ephemeral secret enabled")
	require(s.Bootstrap.EvkDenseToSparse == nil && s.Bootstrap.EvkSparseToDense == nil, "unexpected encapsulation keys")
	require(s.Bootstrap.EvkN1ToN2 == nil && s.Bootstrap.EvkN2ToN1 == nil && s.Bootstrap.EvkRealToCmplx == nil && s.Bootstrap.EvkCmplxToReal == nil, "unexpected ring switching keys")
	for _, p := range s.BP {
		for _, v := range append(p.GaloisElements(bp), bp.GaloisElementForComplexConjugation()) {
			_, err := s.Bootstrap.GetGaloisKey(v)
			must(err)
		}
	}
}

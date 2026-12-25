package comparison

import (
 "github.com/tuneinsight/lattigo/v6/schemes/ckks"
 "github.com/tuneinsight/lattigo/v6/core/rlwe"
)

// All encoding diagnostics, marshaling, hashes and decryption follow the three compute clocks.
func(x *Experiment) VerifyChain(s *Set,rep int)(Trial,[]Precision,[]string,Precision){
 o,tr:=x.run(true,rep)
 pts:=make([]string,0,4)
 for _,c:=range []*rlwe.Ciphertext{x.CT,o.first,o.mid,o.last}{
  b,e:=c.MarshalBinary();must(e);pts=append(pts,hash(b))
 }
 pt:=ckks.NewPlaintext(x.Params.ResidualParameters,0)
 pt.LogDimensions.Cols=x.Layout.LogSlots
 must(x.Encoder.Encode(x.Values,pt))
 v:=make([]complex128,len(x.Values))
 must(x.Encoder.Decode(pt,v))
 return tr,x.diagnose(s,o),pts,ControlPrecision("encoding_only",v,x.Values,x.Active)
}

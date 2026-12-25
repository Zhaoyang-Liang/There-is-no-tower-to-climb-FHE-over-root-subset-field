"""Five-label or legacy public evaluation, with selectable algorithm stages."""
import os
import sys
from time import monotonic
import numpy as np
from refresh import REF,runner,SharedEvaluator,compile_kernel,KeyCache,compile_keys
from batch_switch import compile_batch,batch_switch
from shared_trace import partial
from depth_eval import evaluate


class OptimizedEvaluator(SharedEvaluator):
    def __init__(self,root,lib,keys_lib,batch_lib,leaf=16,group=10,tile=4):
        super().__init__(root,lib)
        if group<1 or tile<1:
            raise ValueError('Invalid scheduling parameters')
        self.cache=KeyCache(keys_lib)
        self.batch_lib=batch_lib
        self.leaf=leaf
        self.group=group
        self.tile=tile
        self.profile=[]

    def evalmod(self,c,doublings,cos_degree,asin_degree):
        if self.leaf and self.pair_product and not asin_degree and doublings>0 and cos_degree==127:
            return evaluate(self,c,doublings,cos_degree,self.leaf)
        return super().evalmod(c,doublings,cos_degree,asin_degree)

    def layer(self,inputs,direction,stage,preloaded=None):
        entries=self.cfg['stages'][direction][stage]
        divisor=runner.weight_scale(self.cfg,direction,stage)
        outputs={}
        labels=sorted({e['output'] for e in entries})
        times=dict(trace=0,switch=0,load=0,batches=[])
        for start in range(0,len(labels),self.group):
            subset=labels[start:start+self.group]
            raw=[]
            vectors=[]
            for o in subset:
                t=monotonic()
                rows=[e for e in entries if e['output']==o]
                source=[inputs[e['input']] for e in rows]
                if preloaded is None:
                    weights=[]
                    for e in rows:
                        runner.validate_weight_scale(self.root,e,self.cfg)
                        weights.append(tuple(np.asarray(z,dtype=object) for z in
                                       runner.WeightFile(self.root/'weights'/e['name'])))
                else:
                    weights=[preloaded[o,e['input']] for e in rows]
                times['load']+=monotonic()-t
                t=monotonic()
                z,H,_=partial(self.lib,self,source,weights)
                raw.append(z)
                vectors.append(H)
                del weights,H
                times['trace']+=monotonic()-t
            t=monotonic()
            M=raw[0].modulus
            if any(c.modulus!=M for c in raw):
                raise ValueError('Unequal output moduli')
            if self.batch_lib is not None and self.fused_switch:
                shifts,stats=batch_switch(self.batch_lib,self,vectors,self.ek,M,self.tile)
                times['batches'].append(stats)
                for o,c,(k0,k1) in zip(subset,raw,shifts):
                    z=runner.Cipher(self.A.normalize(c.c0+k0,M),self.A.normalize(c.c1+k1,M),M)
                    outputs[o]=self.rescale(z,divisor)
                    self.counts['trace_layers']+=1
            else:
                for o,c,H in zip(subset,raw,vectors):
                    outputs[o]=self.rescale(self.linear_weights_finalize(c,H),divisor)
            times['switch']+=monotonic()-t
        self.profile.append(times)
        return outputs


def libraries():
    for name,lib in [('NTT_NATIVE64_LIB','libfull'),('TOOM_NATIVE_LIB','libtoom'),('CRT_NATIVE_LIB','libcrt')]:
        os.environ[name]=str(REF/'native'/(lib+('.dylib' if sys.platform=='darwin' else '.so')))
    return compile_kernel(True),compile_keys(REF/'native'),compile_batch(REF/'native')


def build(root,leaf=16,group=None,tile=None):
    import json
    from pathlib import Path
    cfg=json.loads((Path(root)/'manifest.json').read_text())
    # Use bounded blocks when the N-by-d accumulator no longer fits the tiny test.
    small=cfg['m']==8
    return OptimizedEvaluator(root,*libraries(),leaf=leaf,group=(10 if small else 2) if group is None else group,
                              tile=(4 if small else 1) if tile is None else tile)

"""Public evaluation using shared-pair traces. Only the test driver loads a secret."""
import json
import os
from pathlib import Path
import sys
from time import monotonic

import numpy as np

REF=Path(__file__).resolve().parents[3]/'base'
sys.path[:0]=[str(REF/'scripts'),str(REF/'src')]
import run_distributed_bootstrap as runner
from shared_trace import compile_kernel,partial
from key_cache import KeyCache,compile_keys


class SharedEvaluator(runner.ChebyshevPairEvaluator):
    def __init__(self,root,lib):
        self.root=Path(root)
        self.lib=lib
        cfg=json.loads((self.root/'manifest.json').read_text())
        self.cfg=cfg
        runner.validate_modulus_schedule(cfg)
        if cfg['k']!=3 or cfg['m']>64 or cfg['m']<8 or cfg['m']&(cfg['m']-1):
            raise ValueError('Shared trace requires k=3 and power-of-two m in [8,64]')
        if cfg['m']>8 and sys.platform=='darwin':
            raise RuntimeError('Large ciphertext evaluations require the server')
        A=runner.MonomialRing(runner.CRTNTTRing(cfg['m'],1))
        if A.n!=cfg['N']:
            raise ValueError('Incorrect ring rank')
        B=runner.StructuredTraceAlgebra(A)
        keys=[runner.PackedKeyRows(self.root/'keys'/f'trace-{r:03}') for r in range(B.d)]
        super().__init__(A,B,int(cfg['q']),int(cfg['base']),keys,runner.PackedKeyRows(self.root/'keys/relin'))
        self.ks_special_prime=int(cfg['special'])
        self.evalmod_radius=cfg['J']+2
        settings=json.loads((self.root/'distributed/evaluation-settings.json').read_text())
        self.fused_switch=settings['fused_switch']
        self.pair_product=settings['pair_product']

    def switch(self,L,keys,P):
        if self.fused_switch and getattr(self,'cache',None) is not None:
            result=self.cache.apply(self,L,keys,P)
            if result is not None:
                return result
        return super().switch(L,keys,P)

    def layer(self,inputs,direction,stage):
        entries=self.cfg['stages'][direction][stage]
        divisor=runner.weight_scale(self.cfg,direction,stage)
        outputs={}
        for o in sorted({e['output'] for e in entries}):
            rows=[e for e in entries if e['output']==o]
            source=[inputs[e['input']] for e in rows]
            weights=[]
            for e in rows:
                runner.validate_weight_scale(self.root,e,self.cfg)
                weights.append(tuple(np.asarray(z,dtype=object) for z in
                                     runner.WeightFile(self.root/'weights'/e['name'])))
            raw,moments,_=partial(self.lib,self,source,weights)
            outputs[o]=self.rescale(self.linear_weights_finalize(raw,moments),divisor)
            del weights,raw,moments
        return outputs

    def refresh(self,cipher):
        if cipher.modulus!=self.q:
            raise ValueError('Input must be at the base modulus')
        start=monotonic()
        timings={}
        state={0:runner.Cipher(self.A.normalize(cipher.c0,self.q),self.A.normalize(cipher.c1,self.q),
                               int(self.cfg['Q']))}
        with runner.mp.workdps(90):
            for direction in ('forward','backward'):
                if direction=='backward':
                    t=monotonic()
                    state={i:self.evalmod(state[i],self.cfg['r'],self.cfg['degree'],self.cfg['asin_degree'])
                           for i in range(2)}
                    timings['evalmod']=monotonic()-t
                for stage in range(3):
                    t=monotonic()
                    state=self.layer(state,direction,stage)
                    timings[direction+str(stage)]=monotonic()-t
        result=self.reduce(state[0],self.q**2)
        timings['total_seconds']=monotonic()-start
        return result,timings


def build(root):
    for name,lib in [('NTT_NATIVE64_LIB','libfull'),('TOOM_NATIVE_LIB','libtoom'),('CRT_NATIVE_LIB','libcrt')]:
        os.environ[name]=str(REF/'native'/(lib+('.dylib' if sys.platform=='darwin' else '.so')))
    ev=SharedEvaluator(root,compile_kernel())
    ev.cache=KeyCache(compile_keys(REF/'native'))
    return ev

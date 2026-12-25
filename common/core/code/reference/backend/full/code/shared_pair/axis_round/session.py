"""An optional fixed-bundle session. No inter-session or on-disk caches."""
import json
from pathlib import Path
import numpy as np
from common import load_layer,libraries
from lib import compile_stream
from transpose import Transposed,compile_transpose
from integer_basis import IntegerBasisChange


class DegreeMaps:
    """Degree blocks of the integral Kostka map, optimized for small m."""
    def __init__(self,ev):
        self.n=ev.A.n
        self.blocks=[(i,K.astype(object)) for i,K in IntegerBasisChange(ev.A.m).blocks]
        self.sparse=ev.schur

    def from_schur(self,x):
        x=np.asarray(x,dtype=object)
        if x.shape[-1]!=self.n:raise ValueError('Wrong final dimension')
        X=x.reshape(-1,self.n)
        answer=np.empty_like(X)
        for idx,K in self.blocks:
            answer[:,idx]=X[:,idx]@K
        return answer.reshape(x.shape)

    def to_schur(self,x):
        return self.sparse(x)


class FixedSession(Transposed):
    def __init__(self,root,*libs,degree_maps=True,preload=False,transpose=True,**opts):
        super().__init__(root,*libs,**opts)
        self.transpose=transpose
        self.frozen={}
        if self.A.m>8 and (degree_maps or preload or transpose):
            raise ValueError('Fixture-only options; use engine.build for larger rings')
        if degree_maps:
            self.maps=DegreeMaps(self)
            self.A.from_schur=self.maps.from_schur
            self.A.to_schur=self.maps.to_schur
        if preload:
            for dr in ('forward','backward'):
                for i in range(3):
                    arr=load_layer(self.root,self.cfg,dr,i)
                    for v,w in arr.values():
                        v.flags.writeable=w.flags.writeable=False
                    self.frozen[dr,i]=arr

    def layer(self,inputs,direction,stage,preloaded=None):
        if preloaded is None:preloaded=self.frozen.get((direction,stage))
        if self.transpose:
            return super().layer(inputs,direction,stage,preloaded)
        from engine import AxisEvaluator
        return AxisEvaluator.layer(self,inputs,direction,stage,preloaded)


def build(root,*,threads=4,cache_bytes=6<<20,preload=False,transpose=True,**opts):
    cfg=json.loads((Path(root)/'manifest.json').read_text())
    if cfg['m']!=8:raise ValueError('For the small reference only')
    opts.setdefault('width',3)
    opts.setdefault('schedule','auto')
    return FixedSession(root,*libraries(),threads=threads,stream=compile_stream() if opts.get('width') else None,
                        transpose_lib=compile_transpose() if transpose else None,transpose=transpose,
                        public_limit=cache_bytes,preload=preload,**opts)

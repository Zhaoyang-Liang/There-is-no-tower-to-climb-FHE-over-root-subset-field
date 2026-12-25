"""Offline preparation of two-variable return maps using the same evaluation
key material. The first two main matrices coincide. B3 computes only Re.
Each entry of each two-lane input is split once at its own current modulus.
"""
import numpy as np,math
from time import perf_counter
from forward129 import check
from kernels import ensure_primes
from kernel_adapter import convert_keys
from fused import Composed,library

class Return(Composed):
    def __init__(self,engine):
        t=perf_counter()
        ev=self.ev=engine.ev;self.engine=engine;A=ev.A;m=A.m
        self.lib=lib=library(True,4) if engine.composed.style>=6 else engine.composed.lib
        self.factor=[1]*6
        self.gadget=G=ev.base
        q=int(engine.cfg['q']);D=int(engine.cfg['linear_weight_scales']['backward'][0])
        self.Q=Q=q**3*D**2
        self.work=work=Q*ev.ks_special_prime
        L=m-3;pad=((m-1)*(m-2)//2+7)&~7
        d=self.depth=2
        check(G<Q<G*G and q**3<G*G,'return digits')
        self.tail_one=getattr(engine.opt,'tail_one',False)
        self.fulltop=q**3//2 if self.tail_one else G//2
        def matrix(stage,start):
            y=engine.coeff.tables[stage][:,start:start+2,0]
            a,b=y[0,0],-y[0,1]
            check(np.array_equal(y,np.array([[a,-b],[b,a]])[:len(y)]),'return block')
            return np.ascontiguousarray([a,b],dtype=np.int64)
        tables=[matrix(3,0),matrix(4,2),matrix(5,0),matrix(5,2)]
        check(np.array_equal(tables[0],matrix(4,0)),'return requires identical first two grids')
        self.window={3:(0,2),4:(0,4),5:(4,6 if self.tail_one else 8)}
        peak=max(int(abs(a).max()) for a in tables)
        wc=4*m*3*3*L*(work//2)*peak
        bound=2*3*16*m**3*6*max(2*d*(G//2),2*self.fulltop)*wc
        self.merge=engine.composed.merge
        if self.merge:
            bound+=engine.coeff.extra_bound(range(3,6),Q)
            def diagonal(stage,start):
                y=engine.coeff.tables[stage][:,start:start+2,1]
                a,b=y[0,0],-y[0,1]
                check(np.array_equal(y,np.array([[a,-b],[b,a]])[:len(y)]),'return diagonal symmetry')
                return np.ascontiguousarray([a,b],dtype=np.int64)
            ds=[diagonal(3,0),diagonal(4,2),diagonal(5,0),diagonal(5,2)]
            check(np.array_equal(ds[0],diagonal(4,0)),'return diagonal equality')
        self.bound=bound
        self.ps=ps=ensure_primes(A,bound);nt=len(ps)
        check(nt<=12 and math.prod(ps)>2*bound,'return CRT')
        self.roots=roots=[A.schur.kernels[j].omega for j in range(nt)]
        self.weights=W=np.empty((self.window[5][1],nt,4,m//8,m,pad,8),np.uint64)
        width=ev.ek[0].metadata['width'];n=2*A.n
        check(all(k.metadata['width']==width and len(k)>=d and int(k.metadata['modulus'])%work==0 for k in ev.ek),'return keys')
        batch=perf_counter()-t;convert_s=kernel_s=0.
        for k in range(d):
            t=perf_counter()
            data=[engine.raw[r.path][k*n*width:(k+1)*n*width] for r in ev.ek]
            x=convert_keys(engine.batch_rows,data,width,n,work,ps,ev.parallel,ev.threads)
            convert_s+=perf_counter()-t
            t=perf_counter()
            def prepare(task):
                h,c=divmod(task,2);b,a=divmod(h,nt)
                idx=b*d+k if not self.tail_one or b<2 else 4+(b-2)
                rc=lib.fc_weights(m,ps[a],roots[a],tables[b].ctypes.data,x[a],c,0,pad//8,W[idx,a])
                check(not rc,'return weights %d'%rc)
                if self.merge and c==1:
                    g=int(ev.ks_special_prime)*pow(int(G),k,ps[a])%ps[a]
                    rc=lib.fc_diagonal(m,ps[a],roots[a],ds[b].ctypes.data,g,W[idx,a])
                    check(not rc,'return merged diagonal')
            ev.parallel(prepare,nt*2*(2 if k and self.tail_one else len(tables)))
            kernel_s+=perf_counter()-t
            del x
        self.stats=dict(plan_s=batch,convert_s=convert_s,transform_s=kernel_s,
          bytes=W.nbytes,bound_bits=bound.bit_length(),primes=nt,depth=d,blocks=4,tail_one=self.tail_one,stored_rows=len(W))

    def terms(self,v,M,stage,stat):
        t=perf_counter();A=self.ev.A;G=self.gadget
        start,stop=self.window[stage]
        check(self.Q%M==0 and len(v)==stop-start and all(x.modulus==M for x in v.values()),'return level')
        x=A.normalize(np.asarray([v[i].c1 for i in range(len(v))],dtype=object),M)
        y=(x+G//2)//G
        values=np.stack([x-G*y,y],axis=0).reshape(2,-1,2,A.n).transpose(1,0,2,3).reshape(len(v),2,A.n)
        check(max(map(abs,y.flat))<=self.fulltop,'return top word')
        z=self.contract(values,self.weights[start:stop],stage,M,stat,t)
        return z[:len(self.engine.coeff.tables[stage])]


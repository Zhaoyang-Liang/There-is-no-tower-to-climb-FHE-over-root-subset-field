"""Certified short return tables. Read only the original public key.
The first two layers share q^3 D^2. The final layer is reduced at q^3
before projection to its own product. No change to ciphertext rounding.
"""
import math
from time import perf_counter
import numpy as np
from forward129 import check
from front_project import Projection,divup
from paired_table import PAIRS48
from fused import Composed,library

class ReturnScale(Projection):
    def __init__(self,comp,guard,tables,diag,tail):
        self.op=op=comp.engine.wordops
        m=op.A.m;ev=op.ev;self.g=comp.gadget;self.Q=comp.Q;self.W=comp.work
        self.exactlib=library(False,0)
        check(32<=guard<=60 and m==64 and self.W==ev.ks_special_prime*self.Q,'return conversion')
        self.u,self.omega=PAIRS48[0];u=self.u
        self.lift=False
        self.wire=getattr(comp.engine.opt,'wire_dot',False)
        def per(t,z):
            a=4*m*3*3*(m-3)*int(abs(t).max())+int(abs(z).max())
            return 1+divup(a,u)
        bc=[per(a,z) for a,z in zip(tables,diag)]
        # Each of two complex input blocks has two real inputs, d digits.
        # Use the largest possible digit, separately for the last layer.
        levels=[5] if tail else [3,4]
        direct=max(3*m*6*max(int(row.sum()) for row in comp.engine.coeff.sizes[i]) for i in levels)
        w=self.Q//2 if tail else self.g//2
        inner=2*comp.depth*w*sum(bc)
        self.b=op.convert.row_sum*(3*16*m**3*6*inner+direct)
        self.drop=1 if tail else comp.D
        n=self.Q//self.drop
        T=1;self.ps=[];self.roots=[]
        for p,r in PAIRS48[1:]:
            if T>=n*self.b<<guard:break
            check(1<<47<p<1<<48 and pow(r,64,p)==p-1,'return root')
            self.ps.append(p);self.roots.append(r);T*=p
        check(T>=n*self.b<<guard and len(self.ps)<=12,'return guard margin')
        self.T=T;self.S=T*u
        self.meta=dict(primes=len(self.ps),product_bits=T.bit_length(),block_errors=bc,extra_prime=u,
            guard_actual=math.log2(T/(n*self.b)),guard=guard,direct=direct,digit_bound=w,
            projection_modulus=self.Q,error_bound=self.b,drop=self.drop,basis_row_sum=op.convert.row_sum)
    def finish(self,values,M,drop):
        check(drop==self.drop,'unexpected return divisor')
        return super().finish(values,M,drop)

class ProjectedReturn(Composed):
    def __init__(self,engine,tail=False):
        start=perf_counter()
        self.ev=ev=engine.ev;self.engine=engine;m=ev.A.m
        self.style=min(engine.composed.style,8) if getattr(engine.opt,'shared_return',False) else 6
        check(self.style>=6,'return arithmetic')
        self.lib=library(True,self.style)
        self.factor=[1]*6;self.gadget=G=ev.base
        q=int(engine.cfg['q']);self.D=D=int(engine.cfg['linear_weight_scales']['backward'][0])
        self.Q=Q=q**3 if tail else q**3*D**2
        self.work=work=Q*ev.ks_special_prime
        self.depth=d=1 if tail else 2
        self.tail_one=True
        self.merge=True
        check(m==64 and G**2>q**3*D**2 and engine.composed.merge and engine.opt.tail_one
              and engine.opt.word_chain and engine.opt.word_crt and engine.opt.split_pair,'projected return settings')
        self.fulltop=q**3//2
        self.window={5:(0,2)} if tail else {3:(0,2),4:(0,4)}
        def extract(stage,start,which):
            h=engine.coeff.tables[stage][:,start:start+2,which]
            a,b=h[0,0],-h[0,1]
            check(np.array_equal(np.array([[a,-b],[b,a]])[:len(h)],h),'return projection matrix')
            return np.ascontiguousarray([a,b],np.int64)
        def matrices(i):
            if tail:return [extract(5,0,i),extract(5,2,i)]
            a=extract(3,0,i)
            check(np.array_equal(a,extract(4,0,i)),'return shared main')
            return [a,extract(4,2,i)]
        blocks,diags=matrices(0),matrices(1)
        self.projection=pr=ReturnScale(self,engine.opt.back_guard,blocks,diags,tail)
        self.ps=pr.ps;self.roots=pr.roots;nt=len(pr.ps);self.bound=pr.T//2
        pad=((m-1)*(m-2)//2+7)&~7
        self.weights=W=np.empty((2*d,nt,4,m//8,m,pad,8),np.uint64)
        width=ev.ek[0].metadata['width'];n=2*ev.A.n
        check(all(k.metadata['width']==width and len(k)>=d and int(k.metadata['modulus'])%work==0 for k in ev.ek),'return original key modulus')
        setup=perf_counter()-start;convert=transform=0.
        for k in range(d):
            now=perf_counter()
            data=[engine.raw[r.path][k*n*width:(k+1)*n*width] for r in ev.ek]
            x=pr.keys(data,n,width)
            convert+=perf_counter()-now
            now=perf_counter()
            pr.weights(x,[(i*d+k,t) for i,t in enumerate(blocks)],
                       {i*d+k:t for i,t in enumerate(diags)},k,W)
            del x
            transform+=perf_counter()-now
        self.stats=dict(pair_style=self.style,plan_s=setup,convert_s=convert,transform_s=transform,bytes=W.nbytes,primes=nt,
           depth=d,blocks=2,tail_one=True,projection=pr.meta,stored_rows=2*d)
        if not tail:
            self.last=ProjectedReturn(engine,True)
            h=self.last.stats
            for label in ('bytes','plan_s','convert_s','transform_s','stored_rows','blocks'):
                self.stats[label]+=h[label]
            self.stats['last']=h
            self.stats['first_bytes']=W.nbytes

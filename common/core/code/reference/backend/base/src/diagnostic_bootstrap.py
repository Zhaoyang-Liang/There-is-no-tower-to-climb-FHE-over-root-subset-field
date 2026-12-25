"""Ciphertext representation and basic arithmetic shared by the evaluators.

Phase recovery and dense reference helpers are for client-side diagnostics.
"""
from dataclasses import dataclass
import math,random,time
import numpy as np
import mpmath as mp
from exact_trace import DenseSmallRing,TraceAlgebra


@dataclass
class Cipher:
    c0: np.ndarray
    c1: np.ndarray
    modulus: int


def nearest(x):return int(mp.floor(x+mp.mpf('0.5')))


def embedding(A,dps,return_roots=False):
    mp.mp.dps=dps
    m=A.m;roots=[]
    for j in range(m):
        zeta=mp.exp((2*j+1)*mp.j*mp.pi/m);z=zeta
        for _ in range(dps+30):z=zeta*mp.exp(mp.log(2-z)/m)
        roots.append(z)
    W=mp.matrix(A.n)
    for r,S in enumerate(A.subsets):
        delta=mp.fprod(roots[S[j]]-roots[S[i]] for i in range(3) for j in range(i+1,3))
        for c,J in enumerate(A.subsets):W[r,c]=mp.det(mp.matrix([[roots[i]**j for j in J] for i in S]))/delta
    root_conj=[min(range(m),key=lambda h:abs(roots[h]-mp.conj(z))) for z in roots]
    conjugate=[A.index[tuple(sorted(root_conj[i] for i in S))] for S in A.subsets]
    return (W,conjugate,roots) if return_roots else (W,conjugate)


class Evaluator:
    def __init__(self,A,B,q,base,ek,sq):
        self.A,self.B,self.q,self.base=A,B,q,base
        self.ek,self.sq=ek,sq
        self.counts=dict(mult=0,rescale=0,trace_layers=0,keyswitch_rows=0)

    def reduce(self,c,P):
        if c.modulus%P:raise ValueError('Incompatible moduli')
        return Cipher(self.A.normalize(c.c0,P),self.A.normalize(c.c1,P),P)

    def add(self,a,b):
        P=min(a.modulus,b.modulus);a=self.reduce(a,P);b=self.reduce(b,P)
        return Cipher(self.A.normalize(a.c0+b.c0,P),self.A.normalize(a.c1+b.c1,P),P)

    def scalar(self,c,t):
        return Cipher(self.A.normalize(c.c0*int(t),c.modulus),self.A.normalize(c.c1*int(t),c.modulus),c.modulus)

    def add_const(self,c,t):
        return Cipher(self.A.normalize(c.c0+nearest(self.q*t)*self.A.one,c.modulus),c.c1.copy(),c.modulus)

    def rescale(self,c,divisor=None):
        divisor=self.q if divisor is None else int(divisor)
        if divisor<1 or c.modulus%divisor:raise ValueError('Rescale divisor must divide the ciphertext modulus')
        if c.modulus<divisor*self.q:raise ValueError('Insufficient modulus')
        P=c.modulus//divisor
        rnd=lambda x:self.A.normalize([(2*int(v)+divisor)//(2*divisor) for v in x],P)
        self.counts['rescale']+=1
        return Cipher(rnd(c.c0),rnd(c.c1),P)

    def mul_const(self,c,t):
        return self.rescale(self.scalar(c,nearest(self.q*t)))

    def switch(self,L,keys,P):
        special=getattr(self,'ks_special_prime',1);work_modulus=P*special
        z0=np.zeros(self.A.n,dtype=object);z1=z0.copy()
        if not np.any(L):return z0,z1
        if getattr(self,'fused_switch',False):
            # Multiplication by the k=3 Vandermonde has six signed terms, so
            # ||digit_S||_infty <= 6*floor(base/2). All key components are
            # centered modulo P*special. This bounds the entire integer sum.
            nrows=sum(len(rows) for rows in keys)
            bound=384*self.A.n*6*(self.base//2)*(work_modulus//2)*nrows
            def streamed():
                for value,rows in zip(L,keys):
                    value=self.A.normalize(value,P)
                    for b,a in rows:
                        if not any(value):break
                        digit=(value+self.base//2)%self.base-self.base//2;value=(value-digit)//self.base
                        yield self.A.to_schur(digit),self.A.normalize(b,work_modulus),self.A.normalize(a,work_modulus)
                        self.counts['keyswitch_rows']+=1
                    if any(value):raise ValueError('Insufficient gadget rows')
            z0,z1=(self.A.normalize(self.A.from_schur(v),work_modulus)
                   for v in self.A.schur.sum_mixed_pairs(streamed(),bound,work_modulus))
            if special!=1:
                rnd=lambda z:self.A.normalize([(2*int(v)+special)//(2*special) for v in z],P)
                z0,z1=rnd(z0),rnd(z1)
            return z0,z1
        for value,rows in zip(L,keys):
            value=self.A.normalize(value,P)
            for b,a in rows:
                if not any(value):break
                digit=(value+self.base//2)%self.base-self.base//2
                value=(value-digit)//self.base
                z0=self.A.normalize(z0+self.A.multiply(digit,self.A.normalize(b,work_modulus),work_modulus),work_modulus)
                z1=self.A.normalize(z1+self.A.multiply(digit,self.A.normalize(a,work_modulus),work_modulus),work_modulus)
                self.counts['keyswitch_rows']+=1
            if any(value):raise ValueError('Insufficient gadget rows')
        if special!=1:
            rnd=lambda z:self.A.normalize([(2*int(v)+special)//(2*special) for v in z],P)
            z0,z1=rnd(z0),rnd(z1)
        return z0,z1

    def multiply(self,a,b):
        square=a is b
        P=min(a.modulus,b.modulus);a=self.reduce(a,P);b=a if square else self.reduce(b,P);A=self.A
        d0=A.multiply(a.c0,b.c0,P)
        cross=A.multiply(a.c0,b.c1,P)
        d1=A.normalize(2*cross if square else cross+A.multiply(a.c1,b.c0,P),P)
        d2=A.multiply(a.c1,b.c1,P)
        k0,k1=self.switch([d2],[self.sq],P)
        self.counts['mult']+=1
        return self.rescale(Cipher(A.normalize(d0+k0,P),A.normalize(d1+k1,P),P))

    def linear_raw(self,inputs,operators,aggregate=True):
        """Every operator is (U_mat, multiplication_by_v, L_r matrices).

        L maps are public exact integer maps. Aggregate before digit decomposition.
        """
        P=min(c.modulus for c in inputs);A=self.A
        z0=np.zeros(A.n,dtype=object);z1=z0.copy();total=np.zeros((self.B.d,A.n),dtype=object)
        for c,(U,V,L) in zip(inputs,operators):
            c=self.reduce(c,P);z0=A.normalize(z0+U@c.c0,P);z1=A.normalize(z1+V@c.c1,P)
            current=A.normalize(L@c.c1,P)
            if aggregate:total=A.normalize(total+current,P)
            else:
                k0,k1=self.switch(current,self.ek,P);z0=A.normalize(z0+k0,P);z1=A.normalize(z1+k1,P)
        if aggregate:
            k0,k1=self.switch(total,self.ek,P);z0=A.normalize(z0+k0,P);z1=A.normalize(z1+k1,P)
        self.counts['trace_layers']+=1
        return Cipher(z0,z1,P)

    def linear(self,inputs,operators,aggregate=True):
        return self.rescale(self.linear_raw(inputs,operators,aggregate))

    def linear_weights_partial(self,inputs,weights):
        """Lazy A/B trace evaluation: no dense N by N operator precomputation.

        Weights are integer (v,w) pairs produced by an edge compiler. This
        diagnostic implementation supports a non-complete Johnson graph.
        """
        if len(inputs)!=len(weights) or not inputs:
            raise ValueError('Require matching nonempty inputs and weights')
        P=min(c.modulus for c in inputs);A,B=self.A,self.B
        z0=np.zeros(A.n,dtype=object);z1=z0.copy()
        total=np.zeros((B.d,A.n),dtype=object)
        for c,(v,w) in zip(inputs,weights):
            c=self.reduce(c,P)
            paired=B.apply_pair(w,c.c0,P) if hasattr(B,'apply_pair') else B.pair(w,B.phi(c.c0))
            z0=A.normalize(z0+A.multiply(v,c.c0,P)+paired,P)
            z1=A.normalize(z1+A.multiply(v,c.c1,P),P)
            total=A.normalize(total+B.L_values(w,c.c1,P),P)
        return Cipher(z0,z1,P),total

    def linear_weights_finalize(self,raw,total):
        A=self.A;P=raw.modulus
        k0,k1=self.switch(total,self.ek,P)
        self.counts['trace_layers']+=1
        return Cipher(A.normalize(raw.c0+k0,P),A.normalize(raw.c1+k1,P),P)

    def linear_weights_raw(self,inputs,weights):
        raw,total=self.linear_weights_partial(inputs,weights)
        return self.linear_weights_finalize(raw,total),total

    def polynomial(self,c,coeff):
        """Horner with exact ring ciphertext operations at common working scale q."""
        zero=Cipher(np.zeros(self.A.n,dtype=object),np.zeros(self.A.n,dtype=object),c.modulus)
        out=self.add_const(zero,coeff[-1])
        for a in reversed(coeff[:-1]):out=self.add_const(self.multiply(out,c),a)
        return out

    def evalmod(self,c,doublings,cos_degree,asin_degree):
        # Shifted cosine: cos(2*pi*(z-1/4)) = sin(2*pi*z).
        v=self.mul_const(self.add_const(c,-mp.mpf(1)/4),2*mp.pi/(2**doublings))
        v2=self.multiply(v,v)
        w=self.polynomial(v2,[mp.mpf((-1)**j)/mp.factorial(2*j) for j in range(cos_degree+1)])
        for _ in range(doublings):w=self.add_const(self.scalar(self.multiply(w,w),2),-1)
        w2=self.multiply(w,w)
        poly=self.polynomial(w2,[mp.binomial(2*j,j)/(4**j*(2*j+1)) for j in range(asin_degree+1)])
        return self.mul_const(self.multiply(w,poly),1/(2*mp.pi))


def generate_keys(A,B,Q,base,rng,sigma=1.0,secret_weight=0,special_prime=1):
    small=lambda:np.array([math.floor(rng.gauss(0,sigma)+.5) for _ in range(A.n)],dtype=object)
    if secret_weight:
        if secret_weight%2 or not 0<secret_weight<=A.n:raise ValueError('Even secret weight required')
        s=np.zeros(A.n,dtype=object);ids=rng.sample(range(A.n),secret_weight)
        s[ids[:secret_weight//2]]=1;s[ids[secret_weight//2:]]=-1
    else:s=np.array([rng.choice([-1,0,1]) for _ in range(A.n)],dtype=object)
    mask=lambda:np.array([rng.randrange(Q) for _ in range(A.n)],dtype=object)
    a=mask();e=small();pk=(A.normalize(-A.multiply(a,s,Q)+e,Q),a)
    factor=1;factors=[]
    # Exactly ceil(log_base Q) balanced digits suffice for centered residues.
    # Avoid publishing unnecessary higher-power hints when using subrecord KDM.
    while factor<Q:factors.append(factor);factor*=base
    def hints(target):
        rows=[];errors=[]
        for factor in factors:
            modulus=Q*special_prime
            a=np.array([rng.randrange(modulus) for _ in range(A.n)],dtype=object)
            e=small();b=A.normalize(factor*special_prime*target+e-A.multiply(a,s,modulus),modulus)
            rows.append((b,a));errors.append(e)
        return rows,errors
    pairs=[hints(t) for t in B.phi(s)];sq,sqe=hints(A.multiply(s,s,Q))
    ek=[p[0] for p in pairs]
    return s,pk,ek,sq,[p[1] for p in pairs],sqe


class DenseCompiler:
    def __init__(self,A,B,W,q):
        self.A,self.B,self.W,self.q=A,B,W,q;N=A.n
        eye=np.eye(N,dtype=object);basis=[]
        for j in range(N):basis.append(B.operator(eye[j],np.zeros((B.d,N),dtype=object)))
        for r in range(B.d):
            for j in range(N):
                w=np.zeros((B.d,N),dtype=object);w[r]=eye[j]
                basis.append(B.operator(np.zeros(N,dtype=object),w))
        self.design=np.column_stack([x.ravel() for x in basis])
        if self.design.shape[0]!=self.design.shape[1]:
            raise ValueError('This dense full-map compiler is only for the complete-graph diagnostic')
        self.inverse=mp.matrix(self.design.tolist())**-1

    def compile(self,G):
        A,B,N=self.A,self.B,self.A.n
        target=(self.W**-1)*G*self.W
        if max(abs(mp.im(x)) for x in target)>mp.mpf('1e-30'):
            raise ValueError('Map does not preserve the legal real embedding space')
        flat=mp.matrix([mp.re(target[i,j])*self.q for i in range(N) for j in range(N)])
        coeff=np.array([nearest(x) for x in self.inverse*flat],dtype=object)
        v,w=coeff[:N],coeff[N:].reshape(B.d,N)
        U=B.operator(v,w);V=A.mult_matrix(v)
        eye=np.eye(N,dtype=object)
        L=np.stack([B.L_values(w,eye[j]) for j in range(N)],axis=-1)
        residual=mp.matrix(U.tolist())/self.q-target
        return (U,V,L),float(max(abs(x) for x in residual))


def transform_targets(W,conjugate):
    N=W.rows;C=mp.zeros(N);Pa=mp.zeros(N);Pb=mp.zeros(N);Da=mp.zeros(N);Db=mp.zeros(N)
    heads=[i for i,j in enumerate(conjugate) if i<j]
    for i,j in enumerate(conjugate):
        C[i,j]=1;Pa[i,min(i,j)]=1;Pb[i,max(i,j)]=1
        (Da if i<j else Db)[i,i]=1
    legal=lambda G:(G+C*G.conjugate()*C)/2
    return [Pa*(W**-1),Pb*(W**-1)],[legal(W*Da),legal(W*Db)],heads


def phase(A,c,s):return A.normalize(c.c0+A.multiply(c.c1,s,c.modulus),c.modulus)

def decode(A,W,c,s,scale):return W*mp.matrix([int(x) for x in phase(A,c,s)])/scale

def encrypt(A,pk,message,q,rng):
    # Public-key encryption; this function has no secret-key argument.
    b,a=pk;b=A.normalize(b,q);a=A.normalize(a,q)
    small=lambda:np.array([rng.choice([-1,0,1]) for _ in range(A.n)],dtype=object)
    u,e0,e1=small(),small(),small()
    return Cipher(A.normalize(A.multiply(b,u,q)+message+e0,q),A.normalize(A.multiply(a,u,q)+e1,q),q)


_WORKER_EVALUATOR=None

def set_worker_evaluator(ev,dps):
    global _WORKER_EVALUATOR
    _WORKER_EVALUATOR=ev
    mp.mp.dps=dps

def evalmod_worker(args):
    c,doublings,cos_degree,asin_degree=args
    ev=_WORKER_EVALUATOR
    if ev is None:raise RuntimeError('Worker has no public evaluator')
    previous=ev.counts.copy();start=time.process_time()
    out=ev.evalmod(c,doublings,cos_degree,asin_degree)
    return out,time.process_time()-start,{k:ev.counts[k]-previous[k] for k in previous}

def refresh(ev,c,Q,forward,backward,doublings,cos_degree,asin_degree,aggregate=True,pool=None):
    stages={};snapshots={};start=time.perf_counter()
    raised=Cipher(c.c0.copy(),c.c1.copy(),Q)
    stages['modraise']=time.perf_counter()-start
    start=time.perf_counter();packed=[ev.linear([raised],[op],aggregate) for op in forward]
    stages['forward_and_pack']=time.perf_counter()-start;snapshots['packed']=packed
    start=time.perf_counter()
    if pool is None:
        reduced=[ev.evalmod(x,doublings,cos_degree,asin_degree) for x in packed]
        snapshots['worker_cpu_seconds']=0.
    else:
        jobs=[pool.submit(evalmod_worker,(x,doublings,cos_degree,asin_degree)) for x in packed]
        records=[j.result() for j in jobs];reduced=[r[0] for r in records]
        snapshots['worker_cpu_seconds']=sum(r[1] for r in records)
        for _,_,counts in records:
            for k,v in counts.items():ev.counts[k]+=v
    stages['evalmod_two_paths']=time.perf_counter()-start;snapshots['reduced']=reduced
    start=time.perf_counter();out=ev.linear(reduced,backward,aggregate)
    stages['unpack_and_backward']=time.perf_counter()-start
    snapshots['before_final_modreduce']=out
    out=ev.reduce(out,ev.q**2)
    return out,stages,snapshots

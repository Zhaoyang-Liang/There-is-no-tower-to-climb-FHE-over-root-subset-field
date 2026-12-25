"""Johnson-supported matrix blocks -> A/B integer trace weights (k=3).

Interpolation is public high-precision arithmetic, not a fast compiler claim.
The result uses the actual auxiliary basis u^i v^j, not an arbitrary matrix
oracle. A legal real map is required before integer coefficient rounding.
"""
from itertools import combinations,product
from math import sqrt
import numpy as np
import mpmath as mp
from staged_exterior import completion
from diagnostic_bootstrap import nearest


def packing(plan,a):
    labels=list(product(combinations(range(plan.k),a),
                        combinations(range(plan.k),plan.k-a)))
    lookup={label:i for i,label in enumerate(labels)}
    where={}
    for I in plan.sets[a]:
        for J in plan.sets[plan.k-a]:
            S=tuple(sorted(completion(I+J,plan.m,plan.k)))
            label=(tuple(S.index(i) for i in I),tuple(S.index(j) for j in J))
            where[I,J]=(lookup[label],plan.indices[plan.k][S])
    return labels,where


def packed_stage_blocks(plan,U,a):
    """Explicit blocks J_(a+1) C_a J_a^*: includes invalid-slot projection."""
    _,source=packing(plan,a);_,dest=packing(plan,a+1)
    N=len(plan.sets[plan.k]);blocks={};precise=isinstance(U,mp.matrix)
    norm=(mp.sqrt if precise else sqrt)((a+1)*(plan.k-a))
    for I in plan.sets[a+1]:
        for J in plan.sets[plan.k-a-1]:
            ol,os=dest[I,J]
            for r,i in enumerate(I):
                I0=I[:r]+I[r+1:]
                for j in range(plan.m):
                    if j in J:continue
                    J0=tuple(sorted(J+(j,)));il,ins=source[I0,J0]
                    assert len(set(plan.sets[plan.k][os])-set(plan.sets[plan.k][ins]))<=1
                    key=(ol,il)
                    if key not in blocks:blocks[key]=np.zeros((N,N),object if precise else complex)
                    blocks[key][os,ins]+=((-1)**(a-r+sum(h<j for h in J))*U[i,j]
                                         /norm)
    return blocks


def real_blocks(G,conjugate):
    """Return G_+, G_- preserving H; z'=Gz in two legal H arrays."""
    G=mp.matrix(G.tolist()) if isinstance(G,np.ndarray) else G
    bar=mp.matrix([[mp.conj(G[conjugate[i],conjugate[j]])
                    for j in range(G.cols)] for i in range(G.rows)])
    return (G+bar)/2,(G-bar)/(2*mp.j)


class EdgeCompiler:
    def __init__(self,A,W,conjugate,roots,q):
        self.A,self.W,self.Winv,self.conjugate=A,W,W**-1,conjugate
        self.roots,self.q=roots,int(q);self.d=3*(A.m-3)
        self.powers=list(product(range(3),range(A.m-3)))
        self.plans=[]
        for S in A.subsets:
            complement=tuple(j for j in range(A.m) if j not in S)
            Vu=mp.matrix([[roots[i]**r for r in range(3)] for i in S])
            Vv=mp.matrix([[roots[j]**r for r in range(A.m-3)] for j in complement])
            neighbors=[[A.index[tuple(sorted((set(S)-{i})|{j}))]
                        for j in complement] for i in S]
            self.plans.append((Vu,Vv,Vu**-1,(Vv**-1).T,neighbors))

    def compile(self,G):
        A,N=self.A,self.A.n
        if isinstance(G,np.ndarray):G=mp.matrix(G.tolist())
        if G.rows!=N or G.cols!=N:raise ValueError('Wrong matrix dimension')
        tol=mp.mpf('1e-25')
        if max(abs(G[i,j]-mp.conj(G[self.conjugate[i],self.conjugate[j]]))
               for i in range(N) for j in range(N))>tol:
            raise ValueError('Map does not preserve the legal real embedding space')
        for i,S in enumerate(A.subsets):
            for j,T in enumerate(A.subsets):
                if len(set(S)-set(T))>1 and abs(G[i,j])>tol:
                    raise ValueError('Map has non-Johnson support')
        values=mp.matrix(N,self.d)
        for s,(_,_,iu,ivt,neighbors) in enumerate(self.plans):
            K=mp.matrix([[G[s,t] for t in row] for row in neighbors])
            coeff=iu*K*ivt
            for r,(i,j) in enumerate(self.powers):values[s,r]=coeff[i,j]
        vc=self.Winv*mp.matrix([G[i,i] for i in range(N)])
        wc=self.Winv*values
        imaginary=max(max(abs(mp.im(x)) for x in vc),max(abs(mp.im(x)) for x in wc))
        if imaginary>tol:raise ValueError('Interpolated weights are not real')
        v=np.array([nearest(self.q*mp.re(x)) for x in vc],dtype=object)
        w=np.array([[nearest(self.q*mp.re(wc[j,r])) for j in range(N)]
                    for r in range(self.d)],dtype=object)
        actual=self.matrix_from_weights(v,w)/self.q
        residual=max(sum(abs(actual[i,j]-G[i,j]) for j in range(N)) for i in range(N))
        return (v,w),dict(interpolation_imaginary=float(imaginary),
                         rounding_matrix_infinity=float(residual))

    def matrix_from_weights(self,v,w):
        """Independent forward evaluation of the rounded public weights."""
        N=self.A.n;out=mp.zeros(N)
        diagonal=self.W*mp.matrix([int(x) for x in v])
        slots=self.W*mp.matrix([[int(w[r,j]) for r in range(self.d)] for j in range(N)])
        for s,(Vu,Vv,_,_,neighbors) in enumerate(self.plans):
            out[s,s]=diagonal[s]
            coeff=mp.matrix([[slots[s,r*(self.A.m-3)+j]
                              for j in range(self.A.m-3)] for r in range(3)])
            K=Vu*coeff*Vv.T
            for i,row in enumerate(neighbors):
                for j,t in enumerate(row):out[s,t]=K[i,j]
        return out

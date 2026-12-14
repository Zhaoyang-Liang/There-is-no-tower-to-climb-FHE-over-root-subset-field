"""Exact auxiliary algebra using cubic reductions and Newton trace recurrences.

Same B=A[u,v]/(g(u),h(v)) and root-swap map as exact_trace.TraceAlgebra.
Does not construct F (d*N*N entries), basis tensors, or the Gram tensor.
"""
import numpy as np
from fast_phi import FastPhi


class StructuredTraceAlgebra:
    def __init__(self, ring):
        self.A=ring; self.m=ring.m; self.n=ring.n
        self.vdeg=self.m-3; self.d=3*self.vdeg
        self._phi=ring.root_swap if hasattr(ring,'root_swap') else FastPhi(ring)
        self.one=self.embed(ring.one)
        self.schur_trace=StructuredTraceAlgebra(ring.schur) if hasattr(ring,'schur') else None

    def norm(self, x, q=None):
        x=np.asarray(x,dtype=object)
        return x if q is None else (x+q//2)%q-q//2

    def E(self,x,r,q=None):
        return np.asarray(self.A.elementary(x,r,q),dtype=object)

    def embed(self,x):
        z=np.zeros((self.d,self.n),dtype=object); z[0]=x
        return z

    def phi(self,x): return self._phi(x)

    def _reduce_g(self,raw,q=None):
        z=self.norm(raw,q).copy()
        for j in range(len(z)-1,2,-1):
            c=z[j].copy()
            if any(c):
                for r in (1,2,3): z[j-r]+=(-1)**(r+1)*self.E(c,r,q)
            z[j]=0
        out=np.zeros((3,self.n),dtype=object)
        out[:min(3,len(z))]=z[:3]
        return self.norm(out,q)

    def _reduce_h(self,z,q=None):
        # g*z mod f is g*(z mod h). Divide by the monic cubic g exactly.
        if len(z)<=self.vdeg:
            out=np.zeros((self.vdeg,self.n),dtype=object);out[:len(z)]=z
            return self.norm(out,q)
        t=np.zeros((len(z)+3,self.n),dtype=object)
        for j,c in enumerate(z):
            t[j+3]+=c
            for r in (1,2,3):t[j+3-r]+=(-1)**r*self.E(c,r,q)
        for j in range(len(t)-1,self.m-1,-1):
            c=t[j].copy();t[j-self.m]-=2*c;t[j-self.m+1]+=c;t[j]=0
        out=np.zeros((self.vdeg,self.n),dtype=object)
        for j in range(self.m-1,2,-1):
            c=self.norm(t[j],q).copy();out[j-3]=c;t[j]=0
            for r in (1,2,3):t[j-r]+=(-1)**(r+1)*self.E(c,r,q)
        if np.any(self.norm(t[:3],q)):
            raise ArithmeticError('g does not divide the reduced product')
        return self.norm(out,q)

    def reduce(self,raw,q=None):
        z=self.norm(raw,q).copy()
        for j in range(z.shape[1]):
            z[:3,j]=self._reduce_g(z[:,j],q)
        return np.asarray([self._reduce_h(z[i],q) for i in range(3)],dtype=object).reshape(self.d,self.n)

    def shift(self,x,du,dv):
        z=np.zeros((3+du,self.vdeg+dv,self.n),dtype=object)
        z[du:du+3,dv:dv+self.vdeg]=np.asarray(x).reshape(3,self.vdeg,self.n)
        return self.reduce(z)

    def scale(self,x,a):
        return np.asarray([self.A.multiply(c,a) for c in x],dtype=object)

    def _convolve(self,x,y,q=None):
        # Equal power-of-two lengths, padded at the caller; Karatsuba over A.
        n=len(x)
        if not np.any(x) or not np.any(y):return np.zeros((2*n-1,self.n),dtype=object)
        if n==1:return np.asarray([self.A.multiply(x[0],y[0],q)],dtype=object)
        h=n//2
        a=self._convolve(x[:h],y[:h],q);b=self._convolve(x[h:],y[h:],q)
        c=self._convolve(self.norm(x[:h]+x[h:],q),self.norm(y[:h]+y[h:],q),q)-a-b
        z=np.zeros((2*n-1,self.n),dtype=object)
        z[:n-1]+=a;z[h:h+n-1]+=c;z[n:n+n-1]+=b
        return self.norm(z,q)

    def multiply(self,x,y,q=None):
        if self.schur_trace is not None:
            self.schur_trace.multiplication_method=getattr(self,'multiplication_method','karatsuba')
            return self.norm(self.A.from_schur(self.schur_trace.multiply(self.A.to_schur(x),self.A.to_schur(y),q)),q)
        if getattr(self,'multiplication_method','karatsuba')=='toom':
            from toom_trace import multiply
            return multiply(self,x,y,q)
        return self.multiply_karatsuba(x,y,q)

    def multiply_karatsuba(self,x,y,q=None):
        L=self.vdeg;p=1<<(L-1).bit_length()
        a=np.zeros((3,p,self.n),dtype=object);b=np.zeros_like(a)
        a[:,:L]=np.asarray(x).reshape(3,L,self.n)
        b[:,:L]=np.asarray(y).reshape(3,L,self.n)
        diag=[self._convolve(a[i],b[i],q) for i in range(3)]
        cross=lambda i,j:self._convolve(self.norm(a[i]+a[j],q),self.norm(b[i]+b[j],q),q)-diag[i]-diag[j]
        raw=np.asarray([diag[0],cross(0,1),cross(0,2)+diag[1],cross(1,2),diag[2]],dtype=object)
        return self.reduce(raw[:,:2*L-1],q)

    def _power_action(self,x,j,q=None):
        # Multiply by P_j=sum of j-th powers of the three selected roots.
        if j==0:return 3*x
        v=[3*x,self.E(x,1,q)]
        if j==1:return v[1]
        v.append(self.E(v[1],1,q)-2*self.E(x,2,q))
        for t in range(3,j+1):
            v.append(self.norm(self.E(v[-1],1,q)-self.E(v[-2],2,q)+self.E(v[-3],3,q),q))
        return self.norm(v[j],q)

    def gram_apply(self,z,q=None):
        if self.schur_trace is not None:
            return self.norm(self.A.from_schur(self.schur_trace.gram_apply(self.A.to_schur(z),q)),q)
        L=self.vdeg; z=np.asarray(z,dtype=object).reshape(3,L,self.n)
        traces=np.zeros_like(z)
        for i in range(3):
            rem=self._reduce_g(z[i],q)
            moments=[]
            for b in range(min(3,L)):
                moments.append(self.norm(sum((self._power_action(rem[j],j,q) for j in range(3)),np.zeros(self.n,dtype=object)),q))
                shifted=np.zeros((4,self.n),dtype=object);shifted[1:]=rem
                rem=self._reduce_g(shifted,q)
            for b in range(3,L):
                moments.append(self.norm(self.E(moments[-1],1,q)-self.E(moments[-2],2,q)+self.E(moments[-3],3,q),q))
            for b in range(L):
                traces[i,b]=-moments[b]
                if b==0:traces[i,b]+=self.m*z[i,0]
                for power,value in [(self.m-1,self.m-1),(self.m,-2*self.m)]:
                    j=power-b
                    if 0<=j<L:traces[i,b]+=value*z[i,j]
        out=np.zeros_like(z)
        for a in range(3):
            for b in range(L):
                out[a,b]=sum((self._power_action(traces[i,b],i+a,q) for i in range(3)),np.zeros(self.n,dtype=object))
        return self.norm(out.reshape(self.d,self.n),q)

    def trace_direct(self,z):return self.gram_apply(z)[0]

    def pair(self,x,y,q=None):
        if self.schur_trace is not None:
            return self.norm(self.A.from_schur(self.schur_trace.pair(self.A.to_schur(x),self.A.to_schur(y),q)),q)
        # Tr(x*y) = sum_r x_r * Tr(b_r*y); only d products in A.
        dual=self.gram_apply(y,q);out=np.zeros(self.n,dtype=object)
        for a,b in zip(x,dual):
            if np.any(a) and np.any(b):out+=np.asarray(self.A.multiply(a,b,q),dtype=object)
        return self.norm(out,q)

    def L_values(self,w,c1,q=None):
        if self.schur_trace is not None:
            self.schur_trace.multiplication_method=getattr(self,'multiplication_method','karatsuba')
            return self.norm(self.A.from_schur(self.schur_trace.L_values(self.A.to_schur(w),self.A.to_schur(c1),q)),q)
        return self.gram_apply(self.multiply(w,self.phi(c1),q),q)

    def apply_pair(self,w,c,q=None):
        if self.schur_trace is not None:
            inner=self.schur_trace
            return self.norm(self.A.from_schur(inner.pair(self.A.to_schur(w),inner.phi(self.A.to_schur(c)),q)),q)
        return self.pair(w,self.phi(c),q)

    def operator(self,v,w):
        eye=np.eye(self.n,dtype=object)
        return np.column_stack([np.asarray(self.A.multiply(v,x))+self.pair(w,self.phi(x)) for x in eye])

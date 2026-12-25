"""Accumulate public lower terms inside the final CRT quotient.
The tail on auxiliary primes has no contribution from those terms."""
from fraction_flow import Flow as Regular,ct,os,R,B,N,np,math
from words import Numerator
class Flow(Regular):
    stride_ok=True
    def __init__(self,op):
        super().__init__(op)
        self.plus=ct.CDLL('next/plus.so')
        self.plus.numerator.argtypes=[ct.c_int]*6+[ct.c_void_p]*3+[ct.c_uint64]+[ct.c_void_p]*5
        assert self.plus.start()==214
        self.audit=os.getenv('RS_ADD_CHECK')=='1'
    def product_drop(self,z,item,l,post,post_sign,post_c):
        ps=item.ps;nxt=self.ps[l+1]
        if l==8:
            assert post is None and not post_c and self.ps[l]==ps[:item.count]
            assert math.prod(ps)==item.T and math.prod(nxt)==item.n and item.T%item.n==0
            assert item.mult==item.T//item.m and set(nxt).issubset(ps)
            order=nxt+[q for q in ps if q not in nxt]
            assert len(set(order))==len(order)==len(ps)
            a=np.ascontiguousarray(z[[ps.index(q)for q in order]])
            y=self.drop([(1,a)],order,nxt,b=item.b)
            self.op.stats['basis_exchange']+=1
            if self.audit:
                w=self.op.joined.round(self.op.recover(z.copy(order='C'),ps,item.T//2,item.T),self.op.L[l])
                assert w is not None
                self.op.basis(w,True)
                assert np.array_equal(y,self.op.rns(w,nxt))
                self.op.stats['exchange_checked']+=y.size
            return y
        h=len(nxt);tail=ps[h:];s=len(tail);a=len(self.ps[l])
        pitch=z.strides[0]//(4*N*8)
        assert z.shape==(len(ps),)+self.shape and z.dtype==np.uint64
        assert z.strides==(pitch*4*N*8,2*N*8,N*8,8) and 1<=pitch<=4
        assert ps[:a]==self.ps[l] and item.mult==math.prod(ps[a:]) and 0<h<a
        def fallback():
            return super(Flow,self).product_drop(z.copy(order='C'),item,l,post,post_sign,post_c)
        if isinstance(post,Numerator):
            assert post.l==l+1 and post.terms and len(post.terms)<16
            u=post_sign*item.mult
            terms=[(1,z)]+[(v*u,x) for v,x in post.terms];c=u*post.c
            assert all(x.dtype==np.uint64 and x.shape[1:]==self.shape and x.shape[0]>=a and x.flags.c_contiguous for _,x in terms[1:])
        elif post is None:
            terms=[(1,z)];c=0
        else:return fallback()
        n=len(terms);d=math.prod(tail);b=int(item.b)
        margin=(b*(B//2)+d-1)//d+2*s*self.op.convert.row_sum
        if margin>=B//2 or n+s>32 or s>16:return fallback()
        drivers=np.zeros((len(ps),1+n+s),np.uint64)
        for j,q in enumerate(ps):
            p=int(q);inv=pow(d if j<h else d//p,-1,p)
            drivers[j,0]=(c*inv+(post_c if j<h else 0))%p
            drivers[j,1:n+1]=[int(f)*inv*R%p for f,_ in terms]
            if j<h:drivers[j,n+1:]=[-pow(int(x),-1,p)*R%p for x in tail]
        ptrs=(ct.c_void_p*n)(*(x.ctypes.data for _,x in terms))
        mods=np.asarray(ps,np.uint64)
        out=np.empty((h,)+self.shape,np.uint64)
        rc=self.plus.numerator(h,s,n,a,pitch,self.threads,ptrs,mods.ctypes.data,drivers.ctypes.data,
            margin,*(x.ctypes.data for x in self.scratch),out.ctypes.data)
        if rc==8:
            self.op.stats['joined_fallbacks']+=1
            return fallback()
        assert rc==0,rc
        if self.audit:
            expected=fallback()
            if not np.array_equal(out,expected):raise RuntimeError(('joined numerator',l,pitch,n,int(np.count_nonzero(out!=expected))))
        else:
            self.op.stats['merged_numerators']+=int(post is not None)
            self.op.stats['fractional_verified']+=4*N
            self.op.stats['remainder_limbs']+=s
            self.op.stats['kept_limbs']+=h
        self.op.stats['joined_verified']+=4*N
        self.op.stats['avoided_bytes']+=4*N*8*(int(pitch!=1)*len(ps)+int(n>1)*a)
        return out

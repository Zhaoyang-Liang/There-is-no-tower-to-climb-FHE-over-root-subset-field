"""Exact public EvalMod data plane. Python holds the small polynomial plan.
All large coefficients stay in signed contiguous word arrays between F3 and B1.
Each conversion is checked for width, prime product or nonzero residual carry.
"""
from collections import OrderedDict,Counter
import ctypes as ct
import math,json,time
import numpy as np
from functools import lru_cache
from dataclasses import dataclass
from time import perf_counter
from kernels import ensure_primes
from forward129 import check
from products_fast import go
import rational127 as rat
import run_distributed_bootstrap as runner
from giant import nearest,trim,factor_chebyshev,coefficients

@lru_cache(None)
def native():
    lib=go();i,p=ct.c_int,ct.c_void_p
    lib.rs_linear.argtypes=[i,i,i,p,p,ct.c_char_p]
    lib.rs_digits.argtypes=[i,i,i,i,p,p,ct.c_char_p]
    lib.rs_rns.argtypes=[i,i,i,p,p,p]
    return lib

def extent(modulus):
    # Include a spare sign bit, including for an even modulus's negative tie.
    return ((int(modulus)//2).bit_length()+64)//64
def packed(a,modulus):
    width=8*extent(modulus)
    a=np.asarray(a,dtype=object)
    raw=b''.join(int(x).to_bytes(width,'little',signed=True) for x in a.flat)
    return np.frombuffer(raw,np.uint64).reshape(a.shape+(width//8,))
def unpacked(a):
    width=8*a.shape[-1]
    data=a.tobytes()
    return np.asarray([int.from_bytes(data[j:j+width],'little',signed=True) for j in range(0,len(data),width)],dtype=object).reshape(a.shape[:-1])

@dataclass(eq=False)
class Pair:
    data: np.ndarray
    l: int
@dataclass(eq=False)
class Numerator:
    terms:list
    c:int
    l:int
class Arithmetic:
    def __init__(self,engine,packer,mul_lib):
        self.engine=engine
        self.ev=ev=engine.ev
        self.A=ev.A;self.N=ev.A.n
        self.convert=packer
        self.lib=native()
        self.prod=mul_lib
        self.profile=engine.opt.profile
        self.cache=OrderedDict();self.cache_bytes=0
        self.limit=3<<30
        self.prepared=False
        self.split=None;self.native_split=None;self.native_map={};self.adjust=None
        self.joined=None;self.join_mode='none'
        self.projection={};self.expanded=getattr(engine.opt,'expanded_relin',False)
        self.stats=Counter();self.product_info=[]
        check(self.A.one[0]==1 and not any(self.A.one[1:]),'identity convention')
        check(ev.base%2==1 and ev.ks_special_prime%2==1,'odd modulus')
        check(self.lib.rs_basis(ev.A.m,self.N,0,1,0,None)==0,'basis preflight')
        self.powers={};self.moved=None
        self.merge_scale=getattr(engine.opt,'merge_scale',False)
        self.cfg=engine.cfg
        self.recipe=getattr(engine.opt,'schedule','base')
        self.split_radix=getattr(engine.opt,'split_radix',False)
        self.rowplans={}
        self.spec=None
        self.radius=ev.evalmod_radius
    def linear(self,terms,modulus,constant=0,before=0,num=1,den=1,shape=None):
        # A term consists of an explicit small integer and a signed word array.
        if shape is None:shape=terms[0][1].shape[:-1]
        n=math.prod(shape)
        arrays=[np.ascontiguousarray(a) for f,a in terms]
        check(all(a.shape[:-1]==shape and a.dtype==np.uint64 for a in arrays),'map layout')
        ptrs=(ct.c_void_p*len(terms))(*(a.ctypes.data for a in arrays))
        g=math.gcd(int(num),int(den))
        plan=dict(widths=[a.shape[-1] for a in arrays],factors=[int(f) for f,a in terms],
                  const=int(constant),period=2*self.N,before=int(before),num=int(num)//g,den=int(den)//g,mod=int(modulus))
        out=np.empty(shape+(extent(modulus),),np.uint64)
        rc=self.lib.rs_linear(n,out.shape[-1],len(terms),ptrs,out.ctypes.data,json.dumps(plan).encode())
        check(not rc,'linear word map %d'%rc)
        return out
    def rns(self,src,ps):
        src=np.ascontiguousarray(src);p=np.ascontiguousarray(ps,np.uint64)
        check(src.dtype==np.uint64,'residues')
        out=np.empty((len(ps),)+src.shape[:-1],np.uint64)
        rc=self.lib.rs_rns(src.size//src.shape[-1],src.shape[-1],len(ps),src.ctypes.data,out.ctypes.data,p.ctypes.data)
        check(not rc,'RNS word map %d'%rc)
        return out
    def basis(self,data,forward):
        check(data.flags.c_contiguous and data.flags.writeable and data.shape[-2]==self.N,'basis shape')
        rc=self.lib.rs_basis(self.A.m,self.N,data.size//(data.shape[-1]*self.N),data.shape[-1],int(forward),data.ctypes.data)
        check(not rc,'basis map')
    def recover(self,res,ps,bound,modulus):
        shape=res.shape[1:]
        z=self.convert.reconstruct(res.reshape(len(ps),-1),ps,bound,modulus)
        v=z.view(np.uint64).reshape(shape+(-1,))
        self.basis(v,False)
        return v
    def digits(self,rows,d,wide=False):
        base=int(self.ev.base)
        w=extent(6*base)
        rows=np.ascontiguousarray(rows)
        n=rows.size//rows.shape[-1]
        if self.split_radix:
            check(base==3**80 and w==3,'unexpected radix')
            out=np.empty((d,)+rows.shape[:-1]+(w,),np.uint64)
            f=self.lib.rs_radix80
            f.argtypes=[ct.c_int]*4+[ct.c_void_p]*2
            rc=f(n,rows.shape[-1],d,int(wide),rows.ctypes.data,out.ctypes.data)
            check(not rc,'radix carry %d'%rc)
        else:
            # The reference first performs the original full balanced
            # decomposition, then joins two rows as arbitrary integers.
            out=np.empty((d+int(wide),)+rows.shape[:-1]+(w,),np.uint64)
            rc=self.lib.rs_digits(n,rows.shape[-1],w,d+int(wide),rows.ctypes.data,out.ctypes.data,str(base).encode())
            check(not rc,'gadget carry %d'%rc)
            if wide:
                hi=unpacked(out[d-1])+base*unpacked(out[d])
                limit=1<<(64*w-1)
                check(max(map(abs,hi.flat))*6<limit,'last digit width')
                out=out[:d]
                out[d-1]=packed(hi,limit)
        self.basis(out,True)
        return np.ascontiguousarray(out.transpose(1,0,2,3))
    def stop(self):
        self.cache.clear();self.cache_bytes=0
    def public(self,K,d,ps,emergency=False):
        ev=self.ev
        W=K*ev.ks_special_prime
        key=(K,d,tuple(ps),emergency)
        if key in self.cache:
            self.stats['hit']+=1
            self.cache.move_to_end(key)
            return self.cache[key]
        check(not self.prepared or emergency,'unplanned public spectrum')
        self.stats['miss']+=1
        f=math.comb(2*self.A.m,3)
        size=len(ps)*d*2*f*8
        check(size<=self.limit,'spectrum size')
        while not emergency and self.cache and self.cache_bytes+size>self.limit:
            self.cache_bytes-=self.cache.popitem(last=False)[1].nbytes
        spectrum=np.empty((len(ps),d,2,f),np.uint64)
        if not emergency and K in self.projection:
            from relins import project
            keys=project(self,K,d,ps)
        else:
            keys=self.engine.load(ev.sq,d,W,ps,ev.parallel)
            keys=keys.reshape(len(ps),d,2,self.N)
        custom=self.joined is not None and K in self.projection and not emergency
        def prepare(task):
            j,b=divmod(task,d)
            w=self.joined.plans[K].ws[j] if custom else self.A.schur.kernels[j].omega
            check(not self.prod.prepare_public(self.A.m,ps[j],w,keys[j,b],1,spectrum[j,b]),'key spectrum')
            if self.split and getattr(self.engine.opt,'coset_order',False):self.split.reorder(spectrum[j,b])
        ev.parallel(prepare,len(ps)*d)
        if emergency:return spectrum
        self.cache[key]=spectrum;self.cache_bytes+=spectrum.nbytes
        self.stats['peak_bytes']=max(self.stats['peak_bytes'],self.cache_bytes)
        return spectrum
    def switch_plan(self,K,emergency=False):
        ev=self.ev;P=ev.ks_special_prime;D=ev.base
        W=K*P;d=1
        while D**d<K:d+=1
        weight=(D//2)*d
        if K in self.rowplans:
            policy=self.rowplans[K]
            check(policy.prior==d,'full input gadget rows')
            d=policy.d;weight=policy.bound
        check(d<=len(ev.sq) and int(ev.sq.metadata['modulus'])%W==0,'square key level')
        if not emergency and K in self.projection:
            from relins import plan
            return plan(self,K,d)
        bound=384*self.N*6*weight*(W//2)
        ps=ensure_primes(self.A,bound)
        return d,bound,ps
    def prepare_spectra(self,middle=False):
        # All levels are known before reading a ciphertext. Keep exactly the
        # same row ordering, lifts, prime count and balanced decomposition.
        self.prepared=False
        self.stop()
        self.limit=12<<30
        join_info=self.joined.start() if self.joined else None
        levels=set(self.L)
        q=int(self.cfg['q'])
        if middle:
            check(self.cfg['project_undeclared_slots'],'middle slots')
            levels.add(q*q)
            from message_constants import add_message_constant
            zero=np.zeros(self.N,dtype=object)
            c=runner.Cipher(zero,zero,q)
            E=runner.CapacityEmbedding(self.A)
            v=add_message_constant(self.ev,c,E,self.cfg['message_heads'],0.05,self.cfg['t0'])
            self.plus=packed([[v.c0,v.c1]],q)
        for K in sorted(levels):
            d,bound,ps=self.switch_plan(K)
            self.public(K,d,ps)
        check(len(self.cache)==len(levels),'spectra do not fit')
        self.prepared=True
        return dict(bytes=self.cache_bytes,levels=len(self.cache),middle=middle,joined=join_info,
                    projected_levels=len(self.projection),projected_bits=[self.projection[k][0].bit_length() for k in self.L if k in self.projection])
    def middle(self,c,partner):
        q=int(self.cfg['q']);M=q*q;t=self.cfg['t0']
        in_words=isinstance(c,np.ndarray)
        check((in_words or c.modulus==M) and self.prepared and int(t)==t,'middle level')
        x=Pair(c if in_words else packed([[c.c0,c.c1]],M),0)
        h=self.linear([(int(t),self.raw([(x,Pair(partner,0))],M,False))],M)
        adj=self.switch(h[:,2],M)
        r=self.linear([(1,h[:,:2]),(1,adj)],q,before=M,den=q)
        result=self.linear([(1,r),(1,self.plus)],q)
        if in_words:return result
        a,b=unpacked(result)[0]
        return runner.Cipher(a,b,q)
    def switch(self,rows,K,emergency=False,join=None,unrounded=False,residue_out=False):
        check(not residue_out or join is not None,'residue switch mode')
        ev=self.ev;P=ev.ks_special_prime;W=K*P
        lanes=len(rows);d,bound,ps=self.switch_plan(K,emergency)
        self.stats['calls']+=1;self.stats['lanes']+=lanes
        self.stats['relinearization_rows']+=lanes*d
        self.stats['relinearization_forwards']+=lanes*d*len(ps)
        public=self.public(K,d,ps,emergency)
        c=self.digits(rows,d,K in self.rowplans and self.rowplans[K].wide)
        digits=self.rns(c,ps)
        if join is not None and residue_out and hasattr(self,'bank'):
            item=self.joined.plans[K]
            check(not emergency and d==item.d and ps==item.ps,'native batch layout')
            return self.bank.apply(digits,public,K,join)
        res=np.empty((len(ps),lanes,2,self.N),np.uint64)
        pv=np.asarray(ps,np.uint64)
        wv=np.array([self.A.schur.kernels[j].omega for j in range(len(ps))],np.uint64)
        def run(task):
            j,h=divmod(task,lanes)
            check(not self.prod.switch_block(self.A.m,pv[j:],wv[j:],1,public[j],digits[j,h],d,1,res[j,h],1),'word relin')
        if join is not None:
            item=self.joined.plans[K]
            check(not emergency and len(join[0])==item.count and d==item.d and ps==item.ps,'join layout')
            item.kernel.relin(digits,public,ps,res,join)
            if residue_out:return res
            z=self.recover(res,ps,bound,item.T)
            return self.joined.round(z,K)
        if self.split:self.split.relin(digits,public,ps,res)
        else:ev.parallel(run,len(ps)*lanes)
        if not emergency and K in self.projection:
            from relins import certified
            T=self.projection[K][0]
            z=self.recover(res,ps,bound,T)
            y=certified(self,z,K,d)
            if y is None:
                self.stats['projection_fallback']+=1
                del z,digits,res,c
                return self.switch(rows,K,True)
            self.stats['projection_pass']+=1
            return y
        z=self.recover(res,ps,bound,W)
        if unrounded:return z
        return self.linear([(1,z)],K,before=W,den=P)
    def raw(self,terms,m,pair,plain_peak=None,hold=None):
        mode=2 if pair else int(all(a is b for a,b in terms))
        check(len(terms)>0 and (not pair or len(terms)==1),'dot shape')
        data=[x.data for row in terms for x in (row[:1] if mode==1 else row)]
        lanes=data[0].shape[0]
        check(all(a.shape==data[0].shape for a in data),'dot levels')
        # Same uniform bound as the reference, using the centered input range.
        bound=36*64*2*self.N*(m//2)**2*len(terms)*(2 if pair else 1)
        if plain_peak is not None:
            check(len(terms)==1 and mode==0 and 0<plain_peak<=m//2,'plain peak')
            bound=36*64*2*self.N*(m//2)*plain_peak
        local=self.native_split if m in self.native_map and plain_peak is None else None
        if local:
            ps=self.native_map[m]
            check(not pair and len(terms)<=8 and math.prod(ps)==m and m%2==1,'native level')
            # There is no integer lift in this branch. The centered
            # representative of each residue class has magnitude <=m//2.
            bound=m//2
            self.stats['native_products']+=1
        else:ps=ensure_primes(self.A,bound)
        self.stats['raw_crt_rows']+=len(ps)
        self.stats['raw_forward_count']+=len(ps)*len(data)*2*lanes
        rv=self.rns(np.concatenate(data,axis=1),ps)
        k=2 if pair else 1
        if hold is None:result=np.empty((len(ps),k*lanes,3,self.N),np.uint64)
        else:
            check(local is not None and not pair,'only native products may defer inverse')
            result=np.empty((len(ps),lanes,self.N),np.uint64)
            self.stats['direct_inverse_saved']+=len(ps)*lanes*2
        pv=np.asarray(ps,np.uint64)
        wv=np.array([self.A.schur.kernels[j].omega for j in range(len(ps))],np.uint64)
        def run(task):
            j,h=divmod(task,lanes)
            rc=self.prod.tensor_block(self.A.m,pv[j:],wv[j:],1,rv[j,h],len(terms),mode,result[j,k*h])
            check(not rc,'tensor word block %d'%rc)
        if local:local.raw(rv,ps,len(terms),mode,result,hold)
        elif self.split and len(terms)<=8:self.split.raw(rv,ps,len(terms),mode,result)
        else:self.ev.parallel(run,len(ps)*lanes)
        self.stats['dot_terms']+=lanes*len(terms)
        self.stats['dot_squares']+=lanes*len(terms)*int(mode==1)
        return self.recover(result,ps,bound,m)
    def mov(self,a,l):
        i=a.l
        check(i<=l,'move up')
        if i==l:return a
        if self.moved is not None and (a,l) in self.moved:
            self.stats['moves_reused']+=1
            return self.moved[(a,l)]
        M,S=self.M,self.S
        if self.adjust is not None:
            z=self.linear([(1,a.data)],M[l],num=self.adjust[i,l]*M[l],den=M[i])
        elif not i:
            u=nearest(runner.mp.mpf(S[l])*M[0]/(S[0]*M[l]))
            z=self.linear([(1,a.data)],M[l],num=u*M[l],den=M[0])
        else:
            g=math.gcd(S[i],S[l])
            check(M[i]*(S[l]//g)%(M[l]*(S[i]//g))==0,'scale alignment')
            z=self.linear([(1,a.data)],M[l],num=S[l],den=S[i])
        b=Pair(z,l)
        if self.moved is not None:self.moved[(a,l)]=b
        return b
    def mul(self,terms,pair=False,twice=False,negative=False,post=None,post_sign=1,post_c=0,weight=None):
        l=max(x.l for row in terms for x in row);m=self.M[l];n=self.M[l+1];K=self.L[l]
        if self.profile:t=perf_counter()
        terms=[(self.mov(x,l),self.mov(y,l)) if x is not y else (lambda a:(a,a))(self.mov(x,l)) for x,y in terms]
        if self.join_mode!='none':
            check(not pair,'joined complex products only')
            factor=(-1 if negative else 1)*(2 if twice else 1)
            if weight is not None:
                check(not twice and not negative and 0<abs(weight)<=1<<24,'basis product weight')
                factor=weight
            return self.join_mul(terms,l,factor,post,post_sign,post_c)
        z=self.raw(terms,m,pair)
        fold=self.merge_scale and not pair
        check(fold or (post is None and not post_c),'unexpected post term')
        factor=1
        if pair:
            s=self.linear([(2,z[0::2])],m);c=self.linear([(1,z[1::2])],m)
            z=np.stack((s,c),axis=1).reshape(len(z),3,self.N,-1)
        else:
            factor=2 if twice else 1
            if negative:factor=-factor
            if not fold:
                z=self.linear([(factor,z)],m)
                factor=1
        # F*z is needed only modulo m. A change of representative by m
        # shifts each new quotient by exactly K or n respectively.
        z2=self.linear([(factor,z[:,2])],K,num=K,den=m) if fold or K!=m else z[:,2]
        if self.profile:t1=perf_counter()
        adj=self.switch(z2,K)
        if self.profile:t2=perf_counter()
        g=math.gcd(K,m)
        den=m*(K//g)
        rows=[(factor*(K//g),z[:,:2]),(m//g,adj)]
        if post is not None or post_c:
            check(den%n==0,'integer post alignment')
            if post is not None:rows.append((post_sign*(den//n),self.mov(post,l+1).data))
        out=self.linear(rows,n,constant=(den//n)*post_c,num=n,den=den)
        if self.profile:self.product_info.append([l,round(t1-t,5),round(t2-t1,5),round(perf_counter()-t2,5)])
        if pair:return Pair(out[0::2],l+1),Pair(out[1::2],l+1)
        return Pair(out,l+1)
    def join_mul(self,terms,l,factor,post,post_sign,post_c):
        m,n,K=self.M[l],self.M[l+1],self.L[l]
        W=K*self.ev.ks_special_prime
        lanes=terms[0][0].data.shape[0]
        def raw(hold=None):
            z=self.raw(terms,m,False,hold=hold)
            z2=z[:,2] if hold is None else z
            return z,self.linear([(factor,z2)],K,num=K,den=m)
        if self.profile:t=perf_counter()
        out=None
        absorb=isinstance(post,Numerator)
        if self.joined and not absorb:
            hold=self.joined.hold(lanes,K)
            z,u=raw(hold)
            if self.profile:t1=perf_counter()
            out=self.switch(u,K,join=(hold,factor*self.joined.plans[K].mult))
            del hold,z
            if out is None:self.stats['projection_fallback']+=1
            else:self.stats['projection_pass']+=1
        if out is None:
            z,u=raw()
            if self.profile and (not self.joined or absorb):t1=perf_counter()
            h=self.switch(u,K,emergency=self.joined is not None,unrounded=True)
            g=math.gcd(m,W)
            rows=[(factor*(W//g),z[:,:2]),(m//g,h)]
            const=0
            if absorb:
                check(post.l==l+1,'merged numerator level')
                rows.extend((post_sign*a*(W//g),v) for a,v in post.terms)
                const=post_sign*post.c*(W//g)
                post=None
                self.stats['merged_numerators']+=1
            out=self.linear(rows,n,constant=const,num=n,den=m*(W//g))
        if self.profile:t2=perf_counter()
        if post is not None or post_c:
            rows=[(1,out)]
            if post is not None:rows.append((post_sign,self.mov(post,l+1).data))
            out=self.linear(rows,n,constant=post_c)
        if self.profile:self.product_info.append([l,round(t1-t,5),round(t2-t1,5),round(perf_counter()-t2,5)])
        return Pair(out,l+1)
    def add(self,a,b,sign=1):
        l=max(a.l,b.l)
        return Pair(self.linear([(1,self.mov(a,l).data),(sign,self.mov(b,l).data)],self.M[l]),l)
    def offset(self,a,c):
        return Pair(self.linear([(1,a.data)],self.M[a.l],constant=c),a.l)
    def boundary(self,out,diag,D,stat):
        t=perf_counter()
        m=out[0].modulus
        check(m==out[1].modulus and m%D==0,'diagonal level')
        a=Pair(packed([[out[i].c0,out[i].c1] for i in (0,1)],m),0)
        b=Pair(packed(np.stack([diag,np.zeros_like(diag)],axis=1),m),0)
        bound=max(map(abs,diag.flat))
        raw=self.raw([(a,b)],m,False,bound)
        transfer=int(self.cfg.get('flat',{}).get('transfer',0))
        n=m//D
        if transfer:
            q=int(self.cfg['q']);d=int(self.cfg['linear_weight_scales']['forward'][2])
            check(n==q**15*d**3,'nominal boundary')
            n=(q**3*d**2)<<(606-transfer)
            stat.update(transfer=transfer,entry_bits=n.bit_length())
        v={}
        for i in range(2):
            z=self.linear([(1,raw[1,:2]),(1-2*i,raw[0,:2])],n,before=m,num=n,den=m)
            x,y=unpacked(z)
            v[i]=runner.Cipher(x,y,n)
        stat.update(diagonal_s=perf_counter()-t,diagonal_components=4,diagonal_backend='words')
        return v

    def public_diagonal(self,inputs,diag,D,stat,name):
        t=perf_counter()
        n=len(inputs);m=inputs[0].modulus
        check(len(diag)==n and m%D==0 and all(v.modulus==m for v in inputs.values()),'return diagonal')
        a=Pair(packed([[inputs[i].c0,inputs[i].c1] for i in range(n)],m),0)
        b=Pair(packed(np.stack([diag,np.zeros_like(diag)],axis=1),m),0)
        bound=max(map(abs,diag.flat))
        raw=self.raw([(a,b)],m,False,bound)
        z=self.linear([(1,raw[:,:2])],m//D,before=m,den=D)
        v={}
        for i in range(n):
            x,y=unpacked(z[i])
            v[i]=runner.Cipher(x,y,m//D)
        stat[name+'_s']=perf_counter()-t;stat[name+'_components']=n*2
        return v
    def prepare(self,mode,width,recipe=None):
        from ratio import choose,schedule
        self.spec=spec=choose(self.cfg,mode,width,recipe or self.recipe)
        self.M,self.S,self.L=schedule(self.cfg,spec)
        pad=getattr(self.engine.opt,'key_headroom',0)
        if pad:
            from ratio import divisor_after_drop
            self.L=divisor_after_drop(self.cfg,self.M,self.L,pad)
        margin=getattr(self.engine.opt,'project_relin',0)
        if margin:
            from relins import levels
            check(self.engine.opt.word_chain and self.engine.opt.word_crt and self.engine.opt.bitlane,'projection configuration')
            self.projection=levels(self,margin)
        if self.cfg.get('phase_rns'):
            from phase_rns import moves
            plan=self.cfg['phase_rns']
            self.adjust=moves(plan)
            ps=plan['primes']
            self.native_map={m:ps[:len(ps)-i] for i,m in enumerate(self.M[:-1])}
        self.join_mode=getattr(self.engine.opt,'joint','none')
        from tail_rows import configure
        self.rowplans=configure(self)
        if self.join_mode!='none':
            check(self.join_mode in ('reference','spectral') and not margin and not self.expanded and bool(self.native_map)
              and mode=='complex' and self.engine.opt.word_crt and self.engine.opt.bitlane,'joint settings')
            if self.join_mode=='spectral':
                from joint import Joined
                self.joined=Joined(self,getattr(self.engine.opt,'joint_guard',32))
                self.projection=self.joined.projections
        if getattr(self.engine.opt,'phase_flow',False):
            from residue_flow import Flow,Retry
            self.flow_type=Flow;self.retry_type=Retry
        self.direct_leaf=getattr(self.engine.opt,'direct_leaf',False)
        if self.direct_leaf:check(spec.bank>=0 and self.join_mode!='none' and self.merge_scale,'direct residue leaf settings')
        fit=getattr(self.engine.opt,'fit24',False)
        self.factor_plan=None
        self.polys=None if fit else spec.polynomials(self.radius)
        self.tree=None;self.level_basis=None;self.level_meta=None
        self.doubled=bool(getattr(self.engine.opt,'twice_basis',False))
        self.tilt=getattr(self.engine.opt,'tilt','none')
        self.tilt_meta=None
        if self.tilt!='none':
            check(self.tilt in ('p','q','r') and self.direct_leaf and self.native_map and self.A.m==64
                  and spec.name in ('tree119','rise119','wide119') and self.join_mode!='none' and self.engine.opt.even_square
                  and not getattr(self.engine.opt,'level_basis',False),'tilted polynomial configuration')
        if fit:
            from factor_program import plan
            self.mergelow=getattr(self.engine.opt,'merge_low',False)
            self.batchphase=getattr(self.engine.opt,'batch_phase',False)
            check(self.tilt=='p' and not getattr(self.engine.opt,'level_basis',False) and
                  (self.join_mode=='reference' or (self.batchphase and self.engine.opt.phase_flow)),'factor evaluation settings')
            self.factor_plan=plan(self)
            self.tree='fit24'
            self.tilt_meta=dict(version='fit24',degree_cap=120,target=116,powers=9,terms=9)
            return
        if spec.bank>=0:
            import phase_tree as pt
            mixed=[self.polys[1-j%2][j] for j in range(spec.degree+1)]
            plan=pt.build(spec.degree,width,spec.bank)
            self.tree=pt.compiled(plan,mixed)
            if self.tilt!='none':
                from tilt_plan import compile_tree,SETS,PARENTS
                self.tilt_parents=PARENTS
                num=-1 if self.tilt=='r' else 1
                self.tilt_at=(*SETS[self.tilt][:2],num)
                self.tree,self.tilt_meta=compile_tree(self.tilt,num,1,mixed)
            if getattr(self.engine.opt,'level_basis',False):
                check(self.direct_leaf and self.native_map and self.A.m==64 and spec.name=='tree119'
                      and self.join_mode!='none' and self.engine.opt.even_square,'level basis configuration')
                from level_basis import Basis
                self.level_basis=Basis(spec,self.M,self.S,plan,mixed)
                self.tree=self.level_basis.tree
                self.level_meta=self.level_basis.meta()
        elif getattr(self.engine.opt,'level_basis',False):raise ValueError('level basis requires a tree')
        if self.doubled:
            check(self.tree is not None and self.level_basis is None and self.direct_leaf and self.merge_scale
                  and self.A.m==64 and mode=='complex','uniform gain assumptions')
            self.tree=pt.doubled(self.tree)
        self.mergelow=getattr(self.engine.opt,'merge_low',False)
        if self.mergelow:
            check(self.doubled and self.tilt=='p' and self.join_mode in ('spectral','reference'),'merged low assumptions')
        self.batchphase=getattr(self.engine.opt,'batch_phase',False)
        if self.batchphase:
            check(self.doubled and self.tilt=='p' and self.engine.opt.phase_flow,'batch phase assumptions')
    def low_power(self,x,h):
        if not self.mergelow:return x
        m=self.M[h-1];n=self.M[h]
        check(self.M[x.l]%m==0 and m%n==0,'post numerator')
        f=nearest(self.S[h]*m/(n*self.S[x.l]))
        return Numerator([(f,x.data)],0,h)
    def evaluate(self,inputs,mode,width):
        if getattr(self.engine.opt,'phase_flow',False):
            try:
                return self._evaluate(inputs,mode,width,self.flow_type(self))
            except self.retry_type:
                self.moved=None
                y,stats=self._evaluate(inputs,mode,width)
                stats['cache']['residue_full_retries']=1
                return y,stats
        return self._evaluate(inputs,mode,width)
    def _evaluate(self,inputs,mode,width,flow=None):
        self.stats.clear();self.product_info=[]
        if getattr(self.engine.opt,'reuse_moves',False):self.moved={}
        M,S,L=self.M,self.S,self.L
        in_words=isinstance(inputs,np.ndarray)
        if in_words:check(inputs.shape==(2,2,self.N,extent(M[0])),'packed F3 level')
        else:check(sorted(inputs)==[0,1] and all(c.modulus==M[0] for c in inputs.values()),'F3 level')
        spec=self.spec
        check(spec is not None and spec.mode==mode and spec.width==width,'phase plan')
        depth=spec.degree.bit_length()
        cache={1:Pair(inputs if in_words else packed([[inputs[i].c0,inputs[i].c1] for i in range(2)],M[0]),0)}
        mp=runner.mp
        if self.doubled:
            cache[1]=Pair(self.linear([(2,cache[1].data)],M[0]),0)
            self.stats['basis_gain']=2
        if flow is not None:
            cache[1]=flow.enter(cache[1])
            self.stats['residue_flow']=1
        active=flow or self
        if mode=='cosine':
            offset=nearest(-mp.mpf(S[0])/(4*self.radius))
            cache[1]=self.offset(cache[1],offset)
        def cut(x,l):
            if x.l==l:return x
            check(x.l<l and M[x.l]%M[l]==0,'restricted modulus')
            self.stats['level_restrictions']+=1
            if flow is not None:
                return Pair(x.data[:len(flow.ps[l])],l)
            return Pair(self.linear([(1,x.data)],M[l]),l)
        def basis(j):
            if j in cache:return cache[j]
            if self.level_basis is not None:
                r=self.level_basis.rules[j]
                q=(j-1).bit_length();a,b=r.a,r.b
                v=cut(basis(a),q-1);w=v if a==b else cut(basis(b),q-1)
                z=None if a==b else cut(basis(abs(a-b)),q)
                cache[j]=active.mul([(v,w)],weight=r.factor,post=z,post_sign=r.post,post_c=r.constant)
                check(cache[j].l==q,'restricted basis')
                return cache[j]
            if self.tilt_meta is not None:
                a,b=self.tilt_parents[j]
            elif self.tree is not None:
                import phase_tree as pt
                a,b=pt.parents(j,width)
                if getattr(self.engine.opt,'even_square',False) and j<=width and j%2==0:a=b=j//2
            elif j==2:a=b=1
            elif j%2:a=j//2;b=j-a
            else:a=2*(j//4);b=j-a
            # H_j=T_j on even indices and H_j=J*T_j on odd indices.
            # Both inputs are odd only when building H_2 from H_1.
            odd=(a&1) and (b&1)
            q=(j-1).bit_length()
            inputs=[(basis(a),basis(b))]
            if self.tilt_meta is not None and j==30:
                t,r,sign=self.tilt_at
                l=q-1
                v=active.mov(basis(t),l);z=active.mov(basis(r),l)
                if flow is not None:
                    h=Pair(flow.affine([(1,v.data),(sign,z.data)],flow.ps[l]),l)
                else:h=Pair(self.linear([(1,v.data),(sign,z.data)],M[l]),l)
                inputs=[(h,basis(b)) if a==t else (basis(a),h)]
            if self.merge_scale:
                post=self.low_power(basis(abs(a-b)),q) if a!=b else None
                cache[j]=active.mul(inputs,twice=not self.doubled,negative=(mode=='complex' and odd),
                    post=post,post_sign=-1,post_c=-nearest(S[q]*(2 if self.doubled else 1)) if a==b else 0)
            else:
                x=self.mul(inputs,twice=True,negative=(mode=='complex' and odd))
                cache[j]=self.add(x,basis(abs(a-b)),-1) if a!=b else self.offset(x,-nearest(S[x.l]))
            check(cache[j].l==q,'basis')
            return cache[j]
        def linear(poly,target=None,additive=False):
            terms=[(i,a,basis(i)) for i,a in enumerate(poly) if i and a]
            if not terms:
                check(flow is None,'empty residue leaf')
                return Pair(self.linear([],M[0],constant=nearest(S[0]*poly[0]),shape=(2,2,self.N)),0)
            l=max(y.l for _,_,y in terms)
            j=l+1 if target is None else target
            absorb=additive and self.mergelow
            if absorb:
                check(target is not None and j>l,'post index')
                l=j-1
            m=M[l];n=M[j]
            check(j>l and (target is None or m%n==0),'direct linear drop')
            c=nearest(mp.mpf(S[j])*m*poly[0]/n)
            if target is not None:
                self.stats['direct_leaves']+=1
                self.stats['leaf_moves_avoided']+=int(j>l+1)
            items=[]
            for i,a,y in terms:
                x=active.mov(y,l) if target is None and y.l==0 and l>0 else y
                check(M[x.l]%m==0,'linear alignment')
                factor=nearest(mp.mpf(S[j])*m*a/(n*S[x.l]))
                items.append((factor,x.data))
            if absorb:return Numerator(items,c,j)
            if flow is not None:return flow.linear(items,c,l,j)
            return Pair(self.linear(items,n,constant=c,before=m,num=n,den=m),j)
        def solve(poly,depth):
            poly=trim(poly);n=len(poly)-1
            if n==0 or (n<width and (n-1).bit_length()+1<=depth):return linear(poly)
            pivot=1<<(depth-1);terms=[]
            if n>=pivot:
                check(mode!='complex' or pivot%2==0,'complex pivot')
                hi,poly=factor_chebyshev(poly,pivot)
                terms.append((basis(pivot),solve(hi,depth-1)))
            w=min(width,max(2,pivot//2))
            while len(poly)>w:
                i=(len(poly)-1)//w*w
                check(mode!='complex' or i%2==0,'complex block')
                hi,poly=factor_chebyshev(poly,i)
                terms.append((basis(i),linear(hi)))
            low=linear(poly)
            return self.add(self.mul(terms),low) if terms else low
        polys=self.polys
        if mode=='paired':
            s,c=[solve(poly,depth) for poly in polys]
            cache.clear()
            s,c=self.mov(s,depth),self.mov(c,depth)
            for i in range(spec.doubles-1):s,c=self.mul([(s,c)],pair=True)
            y=self.mul([(s,c)],twice=True)
        elif mode=='complex':
            # The input has previously been rotated by J (one public weight
            # exchange). Use both parities of a single Chebyshev polynomial.
            if self.tree is not None:
                import phase_tree as pt
                if self.factor_plan is not None:
                    from factor_program import evaluate as evaluate_factor
                    y=evaluate_factor(self,flow,cache[1])
                elif flow is not None and self.batchphase:
                    from phase_batch import evaluate as evaluate_batch
                    y=evaluate_batch(self,flow,cache,linear)
                elif self.level_basis is not None:
                    from level_basis import assign
                    y=assign(self.tree,depth,basis,linear,active.mul,cut)
                elif self.direct_leaf:y=pt.assigned(self.tree,depth,basis,linear,active.mul,self.mergelow)
                else:y=pt.evaluate(self.tree,basis,linear,active.mul,self.add,post=self.merge_scale)
            else:
                whole=[polys[1-j%2][j] for j in range(spec.degree+1)]
                y=solve(whole,depth)
            cache.clear();y=active.mov(y,depth)
            for _ in range(spec.doubles):y=active.mul([(y,y)])
            # exp(J*t) - 1 suppresses the large orthogonal DC component.
            y=self.offset(y,-int(S[y.l]))
        else:
            y=solve(polys[1],depth)
            cache.clear();y=self.mov(y,depth)
            for j in range(depth,depth+spec.doubles):y=self.offset(self.mul([(y,y)],twice=True),-int(S[j+1]))
        check(y.l==len(M)-1,'phase output')
        self.moved=None
        if not self.prepared:self.stop()
        if in_words:out=y.data
        else:
            v=unpacked(y.data)
            out={j:runner.Cipher(a,b,M[-1]) for j,(a,b) in enumerate(v)}
        return out,dict(profile=self.product_info,cache=dict(self.stats),exponents=spec.exponents,plan=spec.name,degree=(120 if self.factor_plan is not None else spec.degree),doubles=spec.doubles,
                        key_bits=[k.bit_length() for k in L],divisors=L,arithmetic='wordops-v1',
                        level_basis=self.level_meta,tilt=self.tilt_meta,row_plan=[vars(self.rowplans[k]) for k in L])

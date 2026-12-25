"""Precompose a fixed public one-slot operator with the existing public
evaluation keys. No new ciphertexts of secret functions are created. All
products are reduced only after exact integer recovery. See note 07.
"""
import ctypes as ct,math
from pathlib import Path
from time import perf_counter
import numpy as np
from kernels import build_cpp,word,integer,arr,ensure_primes
from forward129 import check
from kernel_adapter import source,kernels,convert_keys
from words import packed,extent

def library(split=False,style=0):
    fp=()
    if style>=6:
        import hashlib
        fp=('-DFP_ID=0x'+hashlib.sha256((kernels/'fma_pair.hpp').read_bytes()).hexdigest()[:16],
            '-mfma','-ffp-contract=off','-fno-fast-math')
    lib=build_cpp(kernels/'fused.cpp',flags=('-I',str(source),'-mavx512f','-mavx512dq',
                  '-mavx512vl','-mavx512bw','-mprefer-vector-width=512','-fno-strict-aliasing')+
                  (('-DFC_SPLIT=1',) if split else ())+('-DFC_STYLE=%d'%int(style),)+fp)
    i,w,b,z=integer,word,ct.c_void_p,ct.c_size_t
    lib.fc_weights.argtypes=[i,w,w,b,arr,i,i,i,arr]
    lib.fc_digits.argtypes=[i,w,w,arr,i,i,arr]
    lib.fc_contract.argtypes=[i,w,w,i,i,arr,arr,i,i,arr,z,z]
    lib.fc_join.argtypes=[i,w,arr,arr]
    if style==9:lib.fc_compact.argtypes=[w,arr,arr,i]
    if style==9:
        lib.fc_scale_compact.argtypes=[w,w,arr,arr,i]
        lib.fc_verify_shared.argtypes=[w,w,arr,arr]
    lib.fc_promote.argtypes=[i,w,w,arr,arr,i,i]
    lib.fc_contract_stored.argtypes=lib.fc_contract.argtypes+[i,arr]
    lib.fc_diagonal.argtypes=[i,w,w,b,w,arr]
    lib.fc_drop_pair.argtypes=[i,w,w,w,i,arr,arr]
    return lib

class Composed:
    def __init__(self,engine,include_skip=False):
        t=perf_counter()
        ev=self.ev=engine.ev;self.engine=engine;A=ev.A;m=A.m
        self.split=getattr(engine.opt,"split_pair",False)
        self.style=getattr(engine.opt,"pair_style",0)
        self.lib=lib=library(self.split,self.style)
        self.factor=engine.flat['main_factors']
        self.gadget=G=ev.base
        self.Q=Q=int(ev.cfg['Q'])
        self.work=work=Q*ev.ks_special_prime
        f=self.factor
        self.depth=d=16
        L=m-3;pad=((m-1)*(m-2)//2+7)&~7
        assert G**d>Q and G==3**41
        self.fulltop=peak=G//2
        check(0<peak.bit_length()<=136 and G//2<=peak,'last digit size')
        a=engine.coeff.tables[1][:,0,0].copy()
        check((a%f[1]==0).all(),'common scale')
        mat=np.ascontiguousarray(a//f[1],dtype=np.int64)
        for j in (1,2):
            b=engine.coeff.tables[j][:,:2,0]
            x,y=mat
            check(np.array_equal(np.array([[x,-y],[y,x]])*f[j],b),'incompatible public matrices')
        # Reduction in x sends at most 4 units of input magnitude to each
        # target. Correlation extension costs 3, a-sum 3, all b cost L.
        wc=4*m*3*3*L*(work//2)*int(abs(mat).max())
        # Two main inputs, three slots, two remaining variables with max
        # folding weight 4, m input columns and m^2 products per pair.
        bound=2*3*16*m**3*6*((d-1)*(G//2)+peak)*wc
        self.include_skip=include_skip
        self.skip_peak=int(ev.cfg['q'])//2
        self.lift3=getattr(engine.opt,'lift_final_front',False)
        if self.lift3:check(engine.unified and engine.opt.word_chain and include_skip,'lifted forward settings')
        if engine.unified:
            check(include_skip and f[0]==1 and np.array_equal(engine.coeff.tables[0][:,0],engine.coeff.tables[1][:,0]),'all matching blocks')
            if self.lift3:
                shifts=engine.flat['skip_shifts']
                E=int(ev.cfg['linear_weight_scales']['forward'][0])
                self.skip_peak*=max(1<<shifts[1],E<<shifts[2])
            else:self.skip_peak<<=max(engine.flat['skip_shifts'])
            check(self.skip_peak<=G**2//2,'bypass width')
            self.skip_peak=G//2
        if include_skip:
            check(f[1:]==[1,1],'single unscaled bypass')
            alt=[np.ascontiguousarray(engine.coeff.tables[j][:,2,0]) for j in (1,2)]
            check(all(a.shape==mat.shape for a in alt),'bypass shape')
            wskip=4*m*3*3*L*(work//2)*max(int(abs(a).max()) for a in alt)
            bound+=3*16*m**3*6*2*self.skip_peak*wskip
        self.merge=getattr(engine.opt,'merge_direct',False)
        if self.merge:
            check(include_skip,'direct merge requires complete contraction')
            start=int(not engine.unified)
            bound+=engine.coeff.extra_bound(range(start,3),Q)
            J=engine.coeff.tables
            def check_diag(t):
                u,v=J[t][:,0,1]
                if t:check(np.array_equal(J[t][:,:2,1],np.array([[u,-v],[v,u]])),'diagonal symmetry')
                return np.ascontiguousarray([u,v])
            common=check_diag(1)
            check(all(np.array_equal(common,check_diag(i)) for i in range(start,3)),'common diagonal')
            prepared_diag={j:common for j in range(2,d+2)}
            for j,i in [(0,1),(1,1),(d+2,2),(d+3,2)]:prepared_diag[j]=np.ascontiguousarray(J[i][:,2,1])
        self.bound=bound
        self.ps=ps=ensure_primes(A,bound);nt=len(ps)
        check(nt<=24 and math.prod(ps)>2*bound,'fused CRT')
        self.roots=roots=[A.schur.kernels[j].omega for j in range(nt)]
        self.projection=None
        guard=getattr(engine.opt,'front_guard',0)
        if guard:
            from front_project import Projection
            check(include_skip and self.merge,'projected composition')
            self.projection=pr=Projection(self,guard,mat,alt,prepared_diag)
            self.ps=ps=pr.ps;nt=len(ps);self.roots=roots=pr.roots
            self.bound=pr.T//2
        packed48=self.style==9
        if packed48:check(m==64 and self.projection and self.split,'compact branch')
        self.weights=W=np.empty((d+4*int(include_skip),nt,4,m//8,m,pad,6 if packed48 else 8),np.uint64)
        if packed48:
            assert m==64 and d==16 and nt==len(self.projection.ps) and include_skip and self.lift3 and not engine.opt.store_first
        pack_s=0.
        h=ev.ek[0].metadata;width=h['width'];n=2*A.n
        check(all(k.metadata['width']==width and len(k)>=d and int(k.metadata['modulus'])==work for k in ev.ek),'fused keys')
        batch=perf_counter()-t;convert_s=kernel_s=0.
        for k in range(d):
            t=perf_counter()
            data=[engine.raw[r.path][k*n*width:(k+1)*n*width] for r in ev.ek]
            if self.projection:x=self.projection.keys(data,n,width)
            else:x=convert_keys(engine.batch_rows,data,width,n,work,ps,ev.parallel,ev.threads)
            convert_s+=perf_counter()-t
            t=perf_counter()
            blocks=[(k+2*int(include_skip),mat)]
            if include_skip and k<2:blocks.extend([(k,alt[0]),(d+2+k,alt[1])])
            def prepare(task):
                h,c=divmod(task,2);b,a=divmod(h,nt)
                idx,weight=blocks[b]
                rc=lib.fc_weights(m,ps[a],roots[a],weight.ctypes.data,x[a],c,0,pad//8,W[idx,a])
                check(not rc,'public composition %d'%rc)
                if self.merge and c==1:
                    g=int(ev.ks_special_prime)*pow(int(G),k,ps[a])%ps[a]
                    rc=lib.fc_diagonal(m,ps[a],roots[a],prepared_diag[idx].ctypes.data,g,W[idx,a])
                    check(not rc,'merged diagonal')
            if packed48:
                # The uncompressed scratch exists for just this bank of public rows.
                raw=np.empty((len(blocks),nt,4,m//8,m,pad,8),np.uint64)
                matrices=[(i,c) for i,(_,c) in enumerate(blocks)]
                ds={i:prepared_diag[j] for i,(j,_) in enumerate(blocks)}
                self.projection.weights(x,matrices,ds,k,raw)
                start_pack=perf_counter()
                def compact(u):
                    t,g=divmod(u,32)
                    h,j=divmod(t,nt)
                    idx=blocks[h][0]
                    rc=lib.fc_compact(ps[j],raw[h,j],W[idx,j],g)
                    check(not rc,'48 bit packing')
                ev.parallel(compact,len(blocks)*nt*32)
                del raw
                pack_s+=perf_counter()-start_pack
            elif self.projection:self.projection.weights(x,blocks,prepared_diag,k,W)
            else:ev.parallel(prepare,nt*2*len(blocks))
            kernel_s+=perf_counter()-t
            del x
        self.stats=dict(plan_s=batch,convert_s=convert_s,transform_s=kernel_s,
          bytes=W.nbytes,bound_bits=bound.bit_length(),primes=nt,depth=d,top_bits=peak.bit_length(),bypass=include_skip,split_pair=self.split,pair_style=self.style,merge=self.merge)
        if self.projection:self.stats["projection"]=self.projection.meta
        if packed48:self.stats["included_pack_s"]=pack_s

    def promote(self):
        # Postpone expansion until the original evaluation rows are unmapped.
        check(self.split and self.style in (4,5,9) and self.include_skip and self.engine.unified and
              self.engine.opt.word_chain and not hasattr(self,'stored'),'stored spectrum settings')
        W=self.weights;nt=len(self.ps);m=self.ev.A.m
        pad=W.shape[-2];F=m*(2*m-1)
        check(W.flags.c_contiguous and F>pad,'stored layout')
        self.stored=np.empty((nt,4,m//8,m,F-pad,W.shape[-1]),np.uint64)
        def task(j):
            h,b=divmod(j,m//8)
            t,c=divmod(h,2)
            rc=self.lib.fc_promote(m,self.ps[t],self.roots[t],W[1,t],self.stored[t],c,b)
            check(not rc,'precomputation of row zero')
        self.ev.parallel(task,nt*2*(m//8))
        return dict(extra=self.stored.nbytes,replaced=W[1].nbytes,values=F,pad=pad,
            total=W.nbytes+self.stored.nbytes,first_row=1)
    def terms(self,v,M,stage,stat):
        t=perf_counter();ev=self.ev;A=ev.A;engine=self.engine;op=engine.wordops
        ps=self.ps;nt=len(ps);roots=self.roots;W=self.weights
        lib=self.lib;d=self.depth;m=A.m;n=A.n;G=self.gadget;P=ev.ks_special_prime;work=P*M
        if not stage:
            check(engine.unified and self.include_skip and M==self.Q,'first composed application')
            single=np.array([[v[0].c1,np.zeros(n,dtype=object)]],dtype=object)
            check(max(map(abs,single.flat))<=int(ev.cfg['q'])//2,'initial representative')
            return self.contract(single,W[1:2],stage,M,stat,t)
        check(self.work%work==0 and v[1].modulus==M,'composed level')
        x=A.normalize(np.array([v[j].c1 for j in range(2)]),M)
        values=np.empty((d,2,n),object)
        for k in range(d-1):
            y=(x+G//2)//G;values[k]=x-G*y;x=y
        values[-1]=x
        check(max(map(abs,x.flat))<=self.fulltop,'residual digit bound')
        if self.include_skip:
            check(v[2].modulus==M and 1<=stage<=2,'bypass level')
            tail=np.array([[v[2].c1,np.zeros(n,dtype=object)]],dtype=object)
            check(max(map(abs,tail.flat))<=self.skip_peak,'bypass representative')
            values=np.concatenate((tail,values) if stage==1 else (values,tail),axis=0)
            d+=1;W=W[stage-1:stage-1+d]
            check(len(W)==d,'bypass window')
        return self.contract(values,W,stage,M,stat,t)
    def contract(self,values,W,stage,M,stat,t,lines=None,drop=1):
        ev=self.ev;A=ev.A;engine=self.engine;op=engine.wordops
        ps=self.ps;nt=len(ps);roots=self.roots
        lib=self.lib;d=len(values);m=A.m;n=A.n;work=M*ev.ks_special_prime
        check(d==len(W) and W.flags.c_contiguous and W.shape[1]==nt and values.shape[:3]==(d,2,n),'contraction input')
        as_words=values.dtype==np.uint64
        if as_words:
            check(values.ndim==4 and values.shape[-1]==extent(12*self.fulltop+1),'digit width')
            a=values
        else:
            a=packed(values,12*self.fulltop+1).copy()
            op.basis(a,True)
        raw=op.rns(a,ps)
        del a,values
        t1=perf_counter()
        F=m*(2*m-1)
        shared=stage<3 and hasattr(self,'reuse_scale')
        if shared:
            assert stage==self.phase and nt==25 and n==41664 and m==64 and d==(1 if not stage else 9)
            self.phase=(stage+1)%3
            if stage==0:
                assert not np.any(raw[:,0,1])
                self.small=raw[:,0].copy()
                self.shared=np.empty((9,25,64,8128,2,2),np.uint64)
                stat['single_channel_digit']=nt
            else:
                factor=self.reuse_scale[stage-1]
                skip=0 if stage==1 else 8
                def verify(h):
                    check(not lib.fc_verify_shared(ps[h],factor%ps[h],self.small[h],raw[h,skip]),'shared input identity')
                ev.parallel(verify,nt)
                stat.update(shared_digits=nt,checked_residues=2*n*nt)
            D=self.shared
        else:D=np.empty((d,nt,m,F,2,2),np.uint64)
        def digits(u):
            k,h=divmod(u,nt)
            if shared and stage and k==skip:return
            slot=k+int(shared and stage==2)
            rc=lib.fc_digits(m,ps[h],roots[h],raw[h,k],0,m if shared and not stage else 2*m,D[slot,h])
            check(not rc,'composed digit %d'%rc)
        ev.parallel(digits,d*nt)
        t2=perf_counter()
        del raw
        planes=np.empty((nt,4,m,m,m),np.uint64)
        extra=getattr(self,'stored',None)
        if extra is not None:
            k=(self.weights.ctypes.data+self.weights.strides[0]-W.ctypes.data)//W.strides[0]
            check(stage in (0,1,2) and 0<=k<d and
                  W[k].ctypes.data==self.weights[1].ctypes.data,'stored spectrum window')
            if shared:assert k==(0,1,0)[stage]
            stat['pretransformed_slot']=k
        def contract(u):
            j,r=divmod(u,m//8);h,c=divmod(j,2)
            args=(m,ps[h],roots[h],0,d,W[0,h],D[0,h],c,r,planes[h],W.strides[0]//8,D.strides[0]//8)
            if extra is None:rc=lib.fc_contract(*args)
            else:rc=lib.fc_contract_stored(*args,k,extra[h])
            check(not rc,'composed spectral %d'%rc)
        ev.parallel(contract,nt*2*(m//8))
        t3=perf_counter()
        if shared and stage==2:del self.shared,self.small
        del D
        result=np.empty((nt,4*n),np.uint64)
        check(self.merge==(lines is not None),'direct merge selection')
        proj=getattr(self,"projection",None)
        def join(h):
            check(not lib.fc_join(m,ps[h],planes[h],result[h]),'cyclic gather')
            if self.merge:
                for j in range(lines.shape[1]):
                    rc=engine.coeff.directlib.rs_accumulate_first(m,ps[h],1 if proj else ev.ks_special_prime%ps[h],lines[h,j],result[h,2*j*n:])
                    check(not rc,'combined CRT planes')
        ev.parallel(join,nt)
        if self.merge:
            check(as_words and self.factor[stage]==1 and M%drop==0 and drop%2==1,'merged shape or rounding')
            out=op.recover(result.reshape(nt,2,2,n)[:,:lines.shape[1]],ps,self.bound,proj.T if proj else work)
            if proj:
                z=proj.finish(out,M,drop)
                stat['projected_coefficients_verified']=math.prod(z.shape[:-1])
            else:z=op.linear([(1,out)],M//drop,den=ev.ks_special_prime*drop)
        elif as_words:
            out=op.recover(result.reshape(nt,2,2,n),ps,self.bound,work)
            z=op.linear([(self.factor[stage],out)],work)
        else:
            out=engine.reconstruct(result,ps,self.bound,work).reshape(4,n)
            z=A.normalize(A.from_schur(out)*self.factor[stage],work).reshape(2,2,n)
        stat['composed']=dict(decompose_s=t1-t,digit_transform_s=t2-t1,contract_s=t3-t2,
             recover_s=perf_counter()-t3,primes=nt,rows=d,scalar=self.factor[stage])
        return z

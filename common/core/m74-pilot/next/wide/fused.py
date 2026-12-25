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
    lib=ct.CDLL(__import__('os').environ.get('RS_PAIR_LIB','port/pair74.so'))
    i,w,b,z=integer,word,ct.c_void_p,ct.c_size_t
    lib.fc_weights.argtypes=[i,w,w,b,arr,i,i,i,arr]
    lib.fc_digits.argtypes=[i,w,w,arr,i,i,arr]
    lib.fc_contract.argtypes=[i,w,w,i,i,arr,arr,i,i,arr,z,z]
    lib.fc_join.argtypes=[i,w,arr,arr]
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
        self.depth=d=2
        L=m-3;pad=((m-1)*(m-2)//2+7)&~7
        self.fulltop=peak=G//2
        check(G<Q<G**2 and peak==(G-1)//2,'last digit size')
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
            check(self.skip_peak<self.fulltop,'bypass width')
        if include_skip:
            check(f[1:]==[1,1],'single unscaled bypass')
            alt=[np.ascontiguousarray(engine.coeff.tables[j][:,2,0]) for j in (1,2)]
            check(all(a.shape==mat.shape for a in alt),'bypass shape')
            wskip=4*m*3*3*L*(work//2)*max(int(abs(a).max()) for a in alt)
            bound+=3*16*m**3*6*self.skip_peak*wskip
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
            prepared_diag={j:common for j in range(1,d+1)}
            for j,i in [(0,1),(d+1,2)]:prepared_diag[j]=np.ascontiguousarray(J[i][:,2,1])
        self.bound=bound
        self.ps=ps=ensure_primes(A,bound);nt=len(ps)
        check(nt<=48 and math.prod(ps)>2*bound,'fused CRT')
        self.roots=roots=[A.schur.kernels[j].omega for j in range(nt)]
        self.projection=None
        guard=getattr(engine.opt,'front_guard',0)
        if guard:
            from front_project import Projection
            check(include_skip and self.merge,'projected composition')
            self.projection=pr=Projection(self,guard,mat,alt,prepared_diag)
            self.ps=ps=pr.ps;nt=len(ps);self.roots=roots=pr.roots
            self.bound=pr.T//2
        packed48=False
        if packed48:check(m==64 and self.projection and self.split,'compact branch')
        self.weights=W=np.empty((d+2*int(include_skip),nt,4,10,m,pad,6),np.uint64)
        pack_s=0.
        h=ev.ek[0].metadata;width=h['width'];n=2*A.n
        check(all(k.metadata['width']==width and len(k)>=d and int(k.metadata['modulus'])==work for k in ev.ek),'fused keys')
        batch=perf_counter()-t;convert_s=kernel_s=0.
        for k in range(d):
            print('preparing forward digit',k+1,'of',d,'bank GiB',round(W.nbytes/2**30,3),flush=True)
            t=perf_counter()
            data=[engine.raw[r.path][k*n*width:(k+1)*n*width] for r in ev.ek]
            if self.projection:x=self.projection.keys(data,n,width)
            else:x=convert_keys(engine.batch_rows,data,width,n,work,ps,ev.parallel,ev.threads)
            convert_s+=perf_counter()-t
            t=perf_counter()
            blocks=[(k+int(include_skip),mat)]
            if include_skip and k==0:blocks.extend([(0,alt[0]),(d+1,alt[1])])
            # Skip 2 | primary digits | Skip 3. The two uses are contiguous
            # windows. The exact same row-zero key is used for either tail.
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
                raw=np.empty((len(blocks),nt,4,10,m,pad,8),np.uint64)
                matrices=[(i,c) for i,(_,c) in enumerate(blocks)]
                ds={i:prepared_diag[j] for i,(j,_) in enumerate(blocks)}
                self.projection.weights(x,matrices,ds,k,raw)
                start_pack=perf_counter()
                def compact(u):
                    t,g=divmod(u,32)
                    h,j=divmod(t,nt)
                    check(not lib.fc_compact(ps[j],raw[h,j],W[blocks[h][0],j],g),'48 bit packing')
                ev.parallel(compact,len(blocks)*nt*32)
                del raw
                pack_s+=perf_counter()-start_pack
            elif self.projection:
                if k==0 and __import__('os').environ.get('RS_NESTED')=='1':
                    import nested
                    self.projection.weights(x,blocks[:1],prepared_diag,k,W)
                    nested.assemble(self,data,n,width,blocks,prepared_diag,W)
                else:self.projection.weights(x,blocks,prepared_diag,k,W)
            else:ev.parallel(prepare,nt*2*len(blocks))
            kernel_s+=perf_counter()-t
            del x
        if hasattr(self,'short'):
            import nested
            nested.install(self)
        self.stats=dict(plan_s=batch,convert_s=convert_s,transform_s=kernel_s,
          bytes=getattr(self,'allocated',W.nbytes),bound_bits=bound.bit_length(),primes=nt,depth=d,top_bits=peak.bit_length(),bypass=include_skip,split_pair=self.split,pair_style=self.style,merge=self.merge)
        if self.projection:self.stats["projection"]=self.projection.meta
        if packed48:self.stats["included_pack_s"]=pack_s

    def contract(self,values,W,stage,M,stat,t,lines=None,drop=1):
        ev=self.ev;A=ev.A;engine=self.engine;op=engine.wordops
        ps=self.ps;nt=len(ps);roots=self.roots
        lib=self.lib;d=len(values);m=A.m;n=A.n;work=M*ev.ks_special_prime
        if type(values)==tuple:
            tag,raw=values;d=len(W);as_words=True
            check(tag=='residues' and W.flags.c_contiguous and W.shape[1]==nt and
                  raw.shape==(nt,d,2,n) and raw.dtype==np.uint64 and raw.flags.c_contiguous,'direct rows')
            del values
        else:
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
        F=150*149//2
        mode=(stage+1 if stage<3 and hasattr(engine.composed,'shared') else 0)
        if mode:
            from share_digits import activate
            D=activate(self,raw,stage,stat)
        else:D=np.empty((d,nt,2,m,F),np.uint64)
        short=nt if stage==0 else getattr(self,'short',nt)
        assert short==nt or stage in (1,2) and d==3
        def active(h):
            if h<short:return 0,d
            return (1,d) if stage==1 else (0,d-1)
        def digits(u):
            k,h=divmod(u,nt)
            lo,hi=active(h)
            if not lo<=k<hi:return
            if mode==2 and k==0 or mode==3 and k==2:return
            out=k+int(mode==3)
            rc=lib.fc_digits(m,ps[h],roots[h],raw[h,k],0,m if mode==1 else 2*m,D[out,h])
            check(not rc,'composed digit %d'%rc)
        ev.parallel(digits,d*nt)
        t2=perf_counter()
        del raw
        planes=np.empty((nt,4,80,m,m),np.uint64)
        def contract(u):
            j,r=divmod(u,10);h,c=divmod(j,2)
            args=(m,ps[h],roots[h],*active(h),W[0,h],D[0,h],c,r,planes[h],W.strides[0]//8,(D.strides[0]//8)+(mode<<60))
            if hasattr(self,'cached'):
                row=1 if stage==1 else 0
                rc=lib.fc_contract_resident(*args,self.cached[h].ctypes.data,self.cache_columns,row)
            else:rc=lib.fc_contract(*args)
            check(not rc,'composed spectral %d'%rc)
        ev.parallel(contract,nt*2*(10))
        t3=perf_counter()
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
            src=result.reshape(nt,2,2,n)[:,:lines.shape[1]]
            if proj and __import__('os').getenv('RS_LIFT')=='1':
                from lift_stage import finish
                z=finish(proj,src,M,drop,stat)
            else:
                out=op.recover(src,ps,self.bound,proj.T if proj else work)
                if proj:z=proj.finish(out,M,drop)
                else:z=op.linear([(1,out)],M//drop,den=ev.ks_special_prime*drop)
            if proj:stat['projected_coefficients_verified']=math.prod(z.shape[:-1])
        elif as_words:
            out=op.recover(result.reshape(nt,2,2,n),ps,self.bound,work)
            z=op.linear([(self.factor[stage],out)],work)
        else:
            out=engine.reconstruct(result,ps,self.bound,work).reshape(4,n)
            z=A.normalize(A.from_schur(out)*self.factor[stage],work).reshape(2,2,n)
        stat['composed']=dict(decompose_s=t1-t,digit_transform_s=t2-t1,contract_s=t3-t2,
             recover_s=perf_counter()-t3,primes=nt,rows=d,effective_prime_rows=(d-1)*nt+short,scalar=self.factor[stage])
        return z
"""Evaluate products on the strictly increasing frequency triples only."""
import math,time,ctypes as ct
from functools import lru_cache
import numpy as np
from kernel_adapter import kernels,source
from kernels import ensure_primes,build_cpp,word,integer,arr
from forward129 import check

@lru_cache(None)
def library(bitlane=False,fold=False,reuse=False,grouped=False,fpaxis=False,coset=False,short=False):
    if bitlane:
        from tempfile import TemporaryDirectory
        from pathlib import Path
        from kernel_adapter import change
        x=(kernels/'spectra.cpp').read_text().replace('#include "inverse.hpp"',(kernels/'inverse.hpp').read_text().replace('#pragma once',''))
        x=change(x,'namespace spectra {',(kernels/'pair_axis.hpp').read_text().replace('#pragma once','')+'\nnamespace spectra {')
        x=change(x,'    auto& tb=plan(m);','    bitlane::plan(m);\n    auto& tb=plan(m);')
        if fpaxis:
            assert grouped
            x=change(x,'#include "axis_fma.hpp"',(kernels/'axis_fma.hpp').read_text())
            x=change(x,'    bitlane::plan(m);','    bitlane::plan(m).fp_warm(p,omega);')
            x='#define FP_AXIS 1\n'+x
        x=change(x,'''    std::vector<U> a(A.total);
    if(!wedge::transform(a,in,A,p,omega,2))std::fill(a.begin(),a.end(),0);
    std::copy_n(a.data(),a.size(),out);''','    bitlane::plan(m).forward(in,p,omega,out);')
        assert x.count('exterior_inverse::apply(z,A,p,root,out)')==2
        x=x.replace('exterior_inverse::apply(z,A,p,root,out)','bitlane::plan(m).inverse(z.data(),p,root,out)')
        if short:x+='\n'+(kernels/'batch64.hpp').read_text()
        if short:x='#define SHORT_CUBE 1\n'+x
        if coset:x='#define COSET_ORDER 1\n'+x
        with TemporaryDirectory() as d:
            f=Path(d)/'bitlane.cpp';f.write_text(('#define JOINT_DIAGONAL 1\n' if grouped else '')+('#define USE_FOLD 1\n' if fold else '')+('#define REUSE_ROWS 1\n' if reuse else '')+x)
            lib=build_cpp(f,flags=('-I',str(source),'-fopenmp','-mavx512f','-mavx512dq','-mprefer-vector-width=512','-fno-strict-aliasing')+(('-mfma','-ffp-contract=off','-fno-fast-math') if fpaxis else ()))
    else:lib=build_cpp(kernels/'spectra.cpp',flags=('-I',str(source),'-march=native'))
    if coset:lib.rs_order.argtypes=[integer,arr,integer]
    header=[integer,word,word]
    lib.rs_factors.argtypes=header+[arr]
    lib.rs_spectrum.argtypes=header+[arr,integer,arr]
    lib.rs_product.argtypes=header+[arr,integer,integer,integer,arr,arr]
    lib.rs_relinearize.argtypes=header+[arr,integer,integer,arr,arr]
    lib.rs_product_hold.argtypes=lib.rs_product.argtypes
    lib.rs_weight_norm.argtypes=[integer,word,arr,word,arr]
    lib.rs_coadd.argtypes=lib.rs_relinearize.argtypes+[arr,arr,integer]
    lib.rs_direct_pair.argtypes=[integer,word,arr,integer,ct.c_void_p,integer,integer,integer,arr]
    lib.rs_product_indexed.argtypes=header+[arr,integer,ct.c_void_p,integer,integer,integer,integer,arr,arr]
    lib.rs_relinearize_join.argtypes=lib.rs_relinearize.argtypes+[arr,word]
    return lib

class Split:
    def __init__(self,op,prime_bits=2100,bitlane=False,native=None,fold=False,workspace=None,grouped=False,fpaxis=False,coset=False,short=False):
        self.op=op;self.ev=op.ev;self.A=op.A;m=self.A.m
        self.coadd=bool(getattr(getattr(getattr(op,'engine',None),'opt',None),'coadd',False))
        check(not self.coadd or m==64 and bitlane,'direct pair shape')
        self.workspace=None if isinstance(workspace,int) else workspace
        grouped=grouped or bool(getattr(getattr(getattr(op,'engine',None),'opt',None),'axis_diagonal',False))
        fpaxis=fpaxis or bool(getattr(getattr(getattr(op,'engine',None),'opt',None),'fp_axis',False))
        self.coset=coset or bool(getattr(getattr(getattr(op,'engine',None),'opt',None),'coset_order',False))
        check(not self.coset or bitlane and m==64,'coset support')
        short=short or bool(getattr(getattr(getattr(op,'engine',None),'opt',None),'short_cube',False))
        check(not short or (m==64 and bitlane and self.coset),'short transform')
        self.lib=lib=library(bitlane,fold,workspace is not None,grouped or fpaxis,fpaxis,self.coset,short)
        self.m=m;self.n=op.N;self.f=math.comb(m*2,3)
        if native:
            self.ps=ps=native['primes']
            self.w=w=native['roots']
            check(len(ps)==len(w) and all(pow(b,m,p)==p-1 for p,b in zip(ps,w)),'native roots')
        else:
            self.ps=ps=ensure_primes(self.A,1<<prime_bits)
            self.w=w=[self.A.schur.kernels[j].omega for j in range(len(ps))]
        self.norm=np.empty((len(ps),self.f),np.uint64)
        self.thread=self.ev.parallel;self.profile=op.profile
        def plan(j):
            check(not lib.rs_factors(m,ps[j],w[j],self.norm[j]),'factors')
            self.reorder(self.norm[j])
        self.thread(plan,len(ps))
        if isinstance(workspace,int):self.reserve(workspace)
        if self.workspace is not None:check(self.workspace.shape[1:]==(self.f,) and self.workspace.flags.c_contiguous and self.workspace.dtype==np.uint64,'spectrum workspace')
    def weight(self,j,scale):
        v=np.empty(self.f,np.uint64)
        check(not self.lib.rs_weight_norm(self.m,self.ps[j],self.norm[j],scale%self.ps[j],v),'joint factor')
        return v
    def reorder(self,arr):
        if self.coset:
            check(arr.flags.c_contiguous and arr.shape[-1]==self.f,'packed spectra')
            check(not self.lib.rs_order(self.m,arr,arr.size//self.f),'coset order')
    def reserve(self,capacity):
        # One control thread drives all outputs synchronously. The shared
        # storage never contains a live array across two calls to raw/relin.
        check(self.workspace is None and 0<capacity<=2200,'scratch size')
        self.workspace=np.empty((capacity,self.f),np.uint64)
        self.thread(lambda j:self.workspace[j].fill(0),capacity)
        return self.workspace
    def forward(self,src,ps,mono):
        start=time.perf_counter();nt=len(ps)
        assert src.dtype==np.uint64 and src.flags.c_contiguous and src.shape[0]==nt and src.shape[-1]==self.n
        count=src.size//(nt*self.n)
        check(list(ps)==self.ps[:nt],'spectrum primes')
        inp=src.reshape(nt,count,self.n)
        if self.workspace is not None and nt*count<=len(self.workspace):
            out=self.workspace[:nt*count].reshape(nt,count,self.f)
            if self.profile:self.op.stats['reused_spectra']+=nt*count
        else:out=np.empty((nt,count,self.f),np.uint64)
        func=self.lib.rs_spectrum
        def work(u):
            j,t=divmod(u,count)
            check(not func(self.m,ps[j],self.w[j],inp[j,t],mono,out[j,t]),'forward spectrum')
        self.thread(work,count*nt)
        if self.profile:
            self.op.stats['alt_forward_s']+=time.perf_counter()-start
            self.op.stats['alt_transforms']+=count*nt
        return out.reshape(src.shape[:-1]+(self.f,))
    def raw(self,rv,ps,terms,mode,outputs,hold=None,mono=1):
        m=self.m;nt,lanes,parts,n=rv.shape
        check(parts==(2 if mode==1 else 4)*terms and n==self.n and 1<=terms<=8,'spectrum layout')
        batch=6 if mode==2 else 3
        if hold is None:z=outputs.reshape(nt,lanes,batch,n)
        else:check(mode in (0,1) and hold.shape==(nt,lanes,2,self.f) and outputs.shape==(nt,lanes,n),'pending spectra')
        start=time.perf_counter()
        a=self.forward(rv,ps,mono)
        mid=time.perf_counter()
        def work(u):
            v,h=divmod(u,2 if pair else batch)
            j,i=divmod(v,lanes)
            if pair and not h:
                rc=self.lib.rs_direct_pair(m,ps[j],a[j,i],parts,None,terms,mode,0,hold[j,i])
                check(not rc,'direct numerator %d'%rc)
                return
            if pair:h=2
            direct=hold is not None and h<2
            out=hold[j,i,h] if direct else (outputs[j,i] if hold is not None else z[j,i,h])
            f=self.lib.rs_product_hold if direct else self.lib.rs_product
            rc=f(m,ps[j],self.w[j],a[j,i],terms,mode,h,self.norm[j],out)
            check(not rc,'product spectrum %d'%rc)
        pair=self.coadd and hold is not None
        self.thread(work,lanes*nt*(2 if pair else batch))
        if self.profile:
            self.op.stats['raw_in_s']+=mid-start;self.op.stats['raw_out_s']+=time.perf_counter()-mid
    def relin(self,digits,public,ps,result,join=None):
        nt,lanes,d,n=digits.shape;m=self.m
        check(n==self.n and public.shape==(nt,d,2,self.f) and 1<=d<=16,'relin layout')
        start=time.perf_counter()
        a=self.forward(digits,ps,0)
        mid=time.perf_counter()
        def work(u):
            v,h=divmod(u,2);j,i=divmod(v,lanes)
            if self.coadd and join is not None and j<len(join[0]):
                check(abs(join[1])==self.mult,'direct factor')
                rc=self.lib.rs_coadd(m,ps[j],self.w[j],a[j,i],d,h,public[j],result[j,i,h],
                    join[0][j,i,h],self.weighted[j],int(join[1]<0))
            elif join is not None and j<len(join[0]):
                rc=self.lib.rs_relinearize_join(m,ps[j],self.w[j],a[j,i],d,h,public[j],result[j,i,h],join[0][j,i,h],join[1]%ps[j])
            else:rc=self.lib.rs_relinearize(m,ps[j],self.w[j],a[j,i],d,h,public[j],result[j,i,h])
            check(not rc,'relinearization spectrum %d'%rc)
        self.thread(work,nt*lanes*2)
        if self.profile:
            self.op.stats['relin_in_s']+=mid-start;self.op.stats['relin_out_s']+=time.perf_counter()-mid


    def raw_group(self,rv,ps,index,outputs,hold):
        # Distinct inputs only. Physical lanes are the two real channels.
        # The output lane index is (group*2+channel).
        m=self.m;nt,lanes,parts,n=rv.shape;g=len(index)
        assert lanes==2 and n==self.n and parts<=128
        assert outputs.shape==(nt,2*g,n) and hold.shape==(nt,2*g,2,self.f)
        for order,terms,mode,neg in index:
            assert order.dtype==np.int32 and order.flags.c_contiguous
            assert len(order)==terms*(2 if mode else 4) and neg in (0,1)
        start=time.perf_counter()
        a=self.forward(rv,ps,0)
        mid=time.perf_counter()
        def work(u):
            v,h=divmod(u,2 if self.coadd else 3)
            j,i=divmod(v,2*g)
            order,terms,mode,neg=index[i//2]
            if self.coadd and not h:
                rc=self.lib.rs_direct_pair(m,ps[j],a[j,i%2],parts,order.ctypes.data,terms,mode,neg,hold[j,i])
                check(not rc,'grouped direct numerator %d'%rc)
                return
            if self.coadd:h=2
            out=hold[j,i,h] if h<2 else outputs[j,i]
            rc=self.lib.rs_product_indexed(m,ps[j],self.w[j],a[j,i%2],parts,
                    order.ctypes.data,terms,mode,h,neg,self.norm[j],out)
            check(not rc,'indexed spectrum %d'%rc)
        self.thread(work,nt*2*g*(2 if self.coadd else 3))
        if self.profile:
            self.op.stats['raw_in_s']+=mid-start;self.op.stats['raw_out_s']+=time.perf_counter()-mid

"""Compile local ABI adapters before timing. The reference tree is immutable."""
import ctypes as ct
from pathlib import Path
from tempfile import TemporaryDirectory
from functools import lru_cache
from kernels import build_cpp,arr,word,integer
import runtime
import numpy as np

local=Path(__file__).resolve().parent.parent
kernels=next(d/'kernels' for d in (local/'code',local/'src') if (d/'kernels').is_dir())
source=runtime.BACKEND/'switch'
def change(s,old,new):
    if s.count(old)!=1:raise ValueError(f'kernel template change: {old}')
    return s.replace(old,new)
@lru_cache(None)
def preload():
    lib=build_cpp(kernels/'preload.cpp')
    i,p,z=ct.c_int,ct.c_void_p,ct.c_size_t
    lib.weight_stripe.argtypes=[i,i,p,p,p,i,i,p,p,z,i,i]
    lib.merge_stripe.argtypes=[arr,arr,z,z,i,word]
    return lib

@lru_cache(None)
def strided(profile=False):
    # Only the distance to the next digit row changes. This lets the A/B
    # experiment vary output sharing without charging either path a memcpy.
    s=(source/'paired.cpp').read_text()
    s=change(s,'double *timing,int mode) {','double *timing,int mode,int stride) {')
    s=change(s,'            add_time(6);\n        }','            add_time(6);\n        }\n        digits+=size_t(stride-outputs)*choose3(m);')
    if not profile:
        s=s[:s.index('    using Clock=')]+'    auto add_time=[](int){};\n'+s[s.index('    int n=2*m;'):]
    with TemporaryDirectory() as d:
        f=Path(d)/'strided.cpp';f.write_text(s)
        lib=build_cpp(f,flags=('-I',str(source)))
    lib.cube_rows.argtypes=[integer,word,word,arr,arr,integer,integer,arr,
                  np.ctypeslib.ndpointer(dtype=np.float64,flags=('C_CONTIGUOUS','ALIGNED')),integer,integer]
    return lib

@lru_cache(None)
def bridge(tri=True,drop=0,compact=False,wide=False):
    from bridge import compile_bridge
    ref=compile_bridge()
    if not tri and not drop and not compact and not wide:return ref
    s=(runtime.BACKEND/'full/code/shared_pair/fusion/bridge.cpp').read_text()
    if tri:
        s=(kernels/'triangular.hpp').read_text().replace('#pragma once','')+'\n'+s
        s=change(s,'    Basis basis(m);','''    static const Basis basis(m);
    static const bool ok=triangular::valid(basis.sparse);
    if(!ok || m!=basis.m)return 14;''')
        s=change(s,'values(np*N),buf(m*m*m),mono','values(np*N),mono')
        s=change(s,'basis.monomial(src,&values[i*N],buf,p[i])','triangular::solve(basis.sparse,src,&values[i*N],p[i])')
    if drop:
        assert 0<drop<63
        mark='            for(int k=0;k<digits;k++) {'
        s=change(s,mark, f"""            if(mpz_cmp(cap,Mh)>0)return 16;
            mpz_add_ui(x,x,1ULL<<{drop-1});
            mpz_fdiv_q_2exp(x,x,{drop});
"""+mark)
    flags=('-I',str(kernels))
    if wide:
        s=change(s,'return convert_digits(false,m,','return convert_digits(true,m,')
    if compact:
        if not tri:raise ValueError('compact bridge requires triangular solve')
        s='#include <algorithm>\n'+(kernels/'digits.hpp').read_text().replace('#pragma once','')+'\n'+s
        s=change(s,'Vec values(np*N),mono(size_t(nq)*digits*N);','Vec values(np*N); std::vector<digit_carry::Word> mono(size_t(digits)*N);')
        a=s.index('                for(int t=0;t<nq;t++) mono[')
        b=s.index('    }\n    return 0;',a)
        s=s[:a]+"""                if(!mono[k*N+j].read(digit))return 33;
            }
            if(mpz_sgn(x))return 7;
        }
        for(int k=0;k<digits;k++){
            U* target=out+((size_t(r)*digits+k)*outputs+o)*N;
            int rc=digit_carry::emit(&mono[k*N],basis.sparse,N,q,nq,target,size_t(directions)*digits*outputs*N);
            if(rc)return rc;
        }
"""+s[b:]
        flags+=('-mavx512f','-mavx512dq','-mprefer-vector-width=512')
    with TemporaryDirectory() as d:
        f=Path(d)/'bridge_tri.cpp';f.write_text(s)
        lib=build_cpp(f,gmp=True,flags=flags)
    lib.to_digits_block.argtypes=ref.to_digits_block.argtypes
    return lib

@lru_cache(None)
def cube_products():
    # Apply the already tested forward butterfly blocks to relinearization,
    # with a reciprocal-root block transform and row-wise exterior reduction.
    common=runtime.BACKEND/'full/code/shared_pair'
    dot=(common/'fusion/dot.cpp').read_text()
    dot=change(dot,'#include "planned_subset64.cpp"','#include "planned_subset64.cpp"\n#include "cubes.hpp"\n#include "symblocks.hpp"\n#include "inverse.hpp"')
    dot=change(dot,'sym_transform(b,S,n,p,omega);','symlayer::transform(b,n,p,omega);')
    dot=change(dot,'alt_transform(a,A,p,omega,true,false);\n        if(reduce_alt(a,out,m,p))','if(exterior_inverse::apply(a,A,p,omega,out))')
    cached=(common/'cached_keys.cpp').read_text()
    cached=cached[cached.index('extern "C" int prepare_public'):cached.index('extern "C" int apply_public')]
    cached=change(cached,'sym_transform(b,S,n,p,omega);','symlayer::transform(b,n,p,omega);')
    # Store one Montgomery factor on each cached public key. Each digit uses
    # the original lazy forward kernel, identical to the shared switch path.
    cached=change(cached,'    Index S(n+2);','    Index S(n+2); Mult mont((W(1)<<64)%p,p);')
    cached=change(cached,'=*rows++;','=mont(*rows++);')
    fast=(common/'axis_round/adaptive/fast.cpp').read_text()
    fast=fast[fast.index('extern "C" int tensor_block'):]
    fast=fast[:fast.index('        std::vector<int> signs,indices;')]+fast[fast.index('        for(int prime=0;'):]
    fast=fast[:fast.index('                    std::fill(a.begin()')]+'''                    bool active=wedge::transform(a,digits,A,p,omega,4);
                    digits+=choose3(m);
                    if(!active)continue;
'''+fast[fast.index('                    for(int h=0;h<2;h++)'):]
    fast=change(fast,'alt_transform(a,A,p,omega,true,false);\n                if(reduce_alt(a,out,m,p))','if(exterior_inverse::apply(a,A,p,omega,out))')
    finish=(common/'batch_keys.cpp').read_text()
    finish=finish[finish.index('extern "C" int switch_finish'):]
    finish=change(finish,'alt_transform(z,A,p,omega,true,false);\n        if(reduce_alt(z,out,m,p))','if(exterior_inverse::apply(z,A,p,omega,out))')
    code='\n'.join((dot,cached,fast,finish)).replace('U(1)<<61','U(1)<<60')
    # Include content of the new header so the reference compiler's hash
    # also invalidates on edits outside its own source tree.
    code=change(code,'#include "inverse.hpp"',(kernels/'inverse.hpp').read_text().replace('#pragma once',''))
    with TemporaryDirectory() as d:
        f=Path(d)/'product_cubes.cpp';f.write_text(code)
        lib=build_cpp(f,flags=('-I',str(source)))
    lib.tensor_block.argtypes=[integer,arr,arr,integer,arr,integer,integer,arr]
    lib.switch_block.argtypes=[integer,arr,arr,integer,arr,arr,integer,integer,arr,integer]
    lib.prepare_public.argtypes=[integer,word,word,arr,integer,arr]
    lib.switch_finish.argtypes=[integer,word,word,arr,integer,arr]
    return lib

@lru_cache(None)
def vector_rows(profile=False,cached=False):
    if not Path('/proc/cpuinfo').is_file():raise ValueError('CPU feature identification required')
    flags=Path('/proc/cpuinfo').read_text().split('flags',1)[1].splitlines()[0].split()
    if not {'avx512f','avx512dq'}<=set(flags):raise ValueError('AVX-512F and DQ required')
    code=('#include "planned_subset64.cpp"\n#include "cubes.hpp"\n#include "symblocks.hpp"\n'+
          (kernels/'vec8.hpp').read_text()+'\n'+((kernels/'cache8.hpp').read_text()+'\n' if cached else '')+(kernels/'vec_rows.hpp').read_text()).replace('#pragma once','')
    opts=('-I',str(source),'-mavx512f','-mavx512dq','-mavx512vl','-mavx512bw','-mprefer-vector-width=512')
    if cached:opts+=('-DRS_CACHE_GROUPS',)
    with TemporaryDirectory() as d:
        f=Path(d)/'vrows.cpp';f.write_text(code)
        lib=build_cpp(f,flags=opts+(('-DRS_PROFILE',) if profile else ()))
    lib.vec_rows.argtypes=strided(profile).cube_rows.argtypes
    return lib.vec_rows


@lru_cache(None)
def slices():
    from kernels129 import text129,trace129,SHARED,U121,HERE
    s=text129()
    # Keep the source of every trace coefficient and every butterfly the
    # same. Save the pre-recovery rows to decouple slicing from recurrence.
    pos=s.index('extern "C" int joint_layer')
    header=s[:pos];x=s[pos:]
    x=change(x,'int merge,int has_trace) {','int merge,int first,int stop) {')
    x=change(x,'if(nm && !merge)','if(first==2 && nm && !merge)')
    a=x.index('        if(!has_trace)return 0;')
    b=x.index('        const int mode=',a)
    x=x[:a]+'''        if(merge||cached||first<2||stop>m||first>=stop)return 4;
'''+x[b:]
    x=change(x,'        for(int t=m-1;t>=2;t--){','        for(int t=stop-1;t>=first;t--){')
    a=x.index('                if(t<m-1)rec[j].advance();')
    x=x[:a]+'''                U *dst=traces+(size_t(j)*(m-2)+t-2)*a.pairs*m;
                a.collect_rows(sums[j],[&](int i,int u,const U* row){
                    std::copy_n(row,m,dst+size_t(a.rank(i,u))*m);
                });
            }
        }
    }catch(...){return 3;}
    return 0;
}
'''
    code=header+x+(kernels/'slices.hpp').read_text().replace('#pragma once','')
    with TemporaryDirectory() as d:
        f=Path(d)/'slices.cpp';f.write_text(code)
        lib=build_cpp(f,flags=('-I',str(SHARED),'-I',str(U121),'-I',str(HERE),'-march=native'))
    lib.joint_layer.argtypes=trace129().joint_layer.argtypes+[integer]
    lib.rs_collect.argtypes=[integer,word,word,arr,arr,integer]
    return lib

@lru_cache(None)
def key_batch():
    lib=build_cpp(kernels/'key_batch.cpp',gmp=True,flags=('-mavx512f','-mavx512dq','-mprefer-vector-width=512','-fno-strict-aliasing'))
    p,i,z=ct.c_void_p,ct.c_int,ct.c_size_t
    lib.rs_key_batch.argtypes=[p,z,z,i,ct.c_char_p,arr,i,arr,z,z]
    return lib.rs_key_batch

def convert_keys(fn,data,width,step,work,primes,parallel,workers):
    params=[a.ctypes.data for a in data]
    ptrs=(ct.c_void_p*len(data))(*params)
    ps=np.ascontiguousarray(primes,dtype=np.uint64)
    if not all(a.flags.c_contiguous and a.nbytes>=step*width and a.dtype==np.uint8 for a in data):
        raise ValueError('packed key format')
    n=step*len(data)
    dst=np.empty((len(ps),n),np.uint64)
    workers=max(1,min(workers,n))
    mod=str(int(work)).encode()
    def run(j):
        rc=fn(ptrs,width,step,len(data),mod,ps,len(ps),dst,n*j//workers,n*(j+1)//workers)
        if rc:raise ArithmeticError('public key conversion status %d'%rc)
    parallel(run,workers)
    return dst

"""Public coefficient arrays -> exact Schur columns -> CRT, without Python big integers."""
from base123 import *
from trace122 import build_cpp,ctypes,tempfile,lru_cache
from pipeline import sparse_map
from types import SimpleNamespace
from itertools import combinations
from public_integer_weights import array_parts
code=r"""
#include <cstdint>
#include <vector>
using U=uint64_t;
using I=__int128_t;
extern "C" int weight123(int n,int rows,const int64_t* src,const int64_t* lo,const int64_t* hi,int wide,int np,const U* ps,U* out){
    if(n<=0||rows<=0||np<=0)return 1;
    for(int j=0;j<np;j++)if(ps[j]<3||ps[j]>=(U(1)<<61))return 2;
    for(int i=0;i<n*6;i++)if(src[i]<0||src[i]>n)return 3;
    std::vector<I> mono(n+1),s(n);
    for(int r=0;r<rows;r++){
        for(int i=0;i<n;i++)mono[i]=I(lo[r*n+i])+(wide?I(hi[r*n+i])*(I(1)<<32):0);
        for(int i=0;i<n;i++){
            auto a=src+6*i;
            s[i]=mono[a[0]]+mono[a[1]]+mono[a[2]]-mono[a[3]]-mono[a[4]]-mono[a[5]];
        }
        for(int j=0;j<np;j++){
            U p=ps[j];auto dst=out+(uint64_t(j)*rows+r)*n;
            for(int i=0;i<n;i++){
                I rem=s[i]%I(p);
                dst[i]=U(rem<0?rem+p:rem);
            }
        }
    }
    return 0;
}
"""
@lru_cache(None)
def kernel():
    with tempfile.TemporaryDirectory() as tmp:
        f=Path(tmp)/'w123.cpp';f.write_text(code)
        lib=build_cpp(f)
    p=ctypes.c_void_p;i=ctypes.c_int
    lib.weight123.argtypes=[i,i,p,p,p,i,i,p,p]
    return lib
def convert(source,lo,hi,ps):
    n=source.shape[1];rows=lo.size//n
    sm=np.ascontiguousarray(np.asarray(source).T,dtype=np.int64)
    check(sm.shape==(n,6) and lo.shape[-1]==n and lo.size==rows*n,'basis input')
    wide=hi is not None
    if not wide:hi=lo
    check(lo.shape==hi.shape and all(a.dtype==np.int64 and a.flags.c_contiguous for a in [lo,hi]),'limbs')
    primes=np.ascontiguousarray(ps,dtype=np.uint64)
    a=np.empty((len(ps),lo.size),np.uint64)
    check(not kernel().weight123(n,rows,sm.ctypes.data,lo.ctypes.data,hi.ctypes.data,int(wide),len(ps),primes.ctypes.data,a.ctypes.data),'CRT')
    return a
def native_weight(folder,e,source,ps):
    stem=folder/'weights'/e['name']
    parts={s:np.load(str(stem)+'-'+s+'.npy',mmap_mode='r',allow_pickle=False) for s in array_parts(read(stem.with_suffix('.json')))}
    return tuple(convert(source,parts[k],parts.get(k+'-high'),ps) for k in ['v','w'])



// Column conversion following the authors' weights123 & integrated124 kernels.
// Input int64 arrays use lo + (hi << 32), evaluated in signed 128 bits.
// All destinations are preallocated. A task owns [first,last) across all primes.
#include <cstddef>
#include <cstdint>
#include <vector>
using I=__int128_t;
using U=uint64_t;
extern "C" int weight_stripe(int n,int rows,const int64_t* src,const int64_t* lo,
    const int64_t* hi,int wide,int np,const U* ps,U *out,size_t stride,int first,int last) {
    if(n<=0||rows<=0||np<=0||first<0||first>=last||last>rows||stride<size_t(rows)*n)return 1;
    for(int j=0;j<np;j++)if(ps[j]<3||ps[j]>=(U(1)<<61))return 2;
    std::vector<I> mono(n+1),column(n);
    for(int r=first;r<last;r++){
        for(int i=0;i<n;i++)mono[i]=I(lo[r*n+i])+(wide?I(hi[r*n+i])*(I(1)<<32):0);
        for(int i=0;i<n;i++){
            auto a=src+6*i;
            column[i]=mono[a[0]]+mono[a[1]]+mono[a[2]]-mono[a[3]]-mono[a[4]]-mono[a[5]];
        }
        for(int j=0;j<np;j++){
            U p=ps[j];auto dst=out+size_t(j)*stride+size_t(r)*n;
            for(int i=0;i<n;i++){
                I rem=column[i]%I(p);
                dst[i]=U(rem<0?rem+p:rem);
            }
        }
    }
    return 0;
}
// All operands canonical and p < 2^60. The state remains canonical at each step.
extern "C" int merge_stripe(U* dst,const U* base,size_t step,size_t n,int count,U p) {
    if(p<2||p>=(U(1)<<60)||count<1||step<n)return 1;
    for(int k=0;k<count;k++){
        const U* src=base+k*step;
        for(size_t i=0;i<n;i++){
            U s=dst[i]+src[i];
            dst[i]=s>=p?s-p:s;
        }
    }
    return 0;
}

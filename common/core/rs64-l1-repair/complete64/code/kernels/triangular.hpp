#pragma once
#include <array>
#include <cstdint>
#include <vector>
namespace triangular {
// For t=(a,b+1,c+2), the Vandermonde relation is
// S_t=M_t+M_1+M_2-M_3-M_4-M_5 in the authors' sparse indexing.
// Every present index 1..5 is earlier in lexicographic triple order.
using u64=uint64_t;
using Rows=std::vector<std::array<int,6>>;
inline bool valid(const Rows& rows) {
    for(int i=0;i<int(rows.size());i++){
        if(rows[i][0]!=i)return false;
        for(int a=1;a<6;a++)if(rows[i][a]<-1||rows[i][a]>=i)return false;
    }
    return true;
}
inline u64 normalize(u64 s,u64 p) {
    if(s>=4*p)s-=4*p;
    if(s>=2*p)s-=2*p;
    if(s>=p)s-=p;
    return s;
}
// Precondition: canonical input, 0<p<2^61, sparse indices validated.
// With the 2p bias, the accumulator belongs to [0,6p).
inline bool solve(const Rows& rows,const u64* src,u64* dst,u64 p) {
    if(!p || p>=(u64(1)<<61))return false;
    auto rd=[&](int j)->u64{return j<0?0:dst[j];};
    for(int i=0;i<int(rows.size());i++){
        auto r=rows[i];
        u64 v=src[i]+2*p+rd(r[3])+rd(r[4])+rd(r[5])-rd(r[1])-rd(r[2]);
        dst[i]=normalize(v,p);
    }
    return true;
}
}

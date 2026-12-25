#include <memory>
namespace exterior {
#include "cubes.hpp"
#include "symblocks.hpp"
}
// The weight transform uses DIF, so the three frequency indices must be reversed.
extern "C" int packed_symmetric(int m,U p,U omega,const U* src,U* dest,int baseline) {
    if(m<8||m>64||(m&(m-1))||p>=(U(1)<<60)||p<5)return 1;
    try {
        if(baseline) {
            auto a=Stream(m,p,omega).packed_input(src);
            std::copy(a.begin(),a.end(),dest);return 0;
        }
        int n=2*m;
        exterior::Index S(n+2);
        Vec buf(S.total);
        auto rev=exterior::reversal(n);
        Factor mont((Wide(1)<<64)%p,p);
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++)
            buf[exterior::sym(S,rev[k-2],rev[j-1],rev[i])]=mont(*src++);
        exterior::symlayer::transform(buf,n,p,omega);
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=0;k<n;k++)
            *dest++=buf[exterior::sym(S,rev[i],rev[j],rev[k])];
        return 0;
    }catch(...){return 2;}
}

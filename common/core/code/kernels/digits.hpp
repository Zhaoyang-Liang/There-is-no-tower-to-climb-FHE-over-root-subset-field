#pragma once
// Small balanced gadget digits converted to all NTT primes after ONE
// integer six-term basis map. No approximation of ciphertext arithmetic.
#include <cstdint>
#include <immintrin.h>
#include <gmp.h>
#include <array>
#include <vector>
namespace digit_carry {
using U=uint64_t;
using W=__uint128_t;
using V=__m512i;
constexpr U B=U(1)<<60,mask=B-1;
struct Word {
    U lo,mid,hi;
    inline void add(Word y){
        W x=(W(mid)<<64)|lo;
        W z=x+((W(y.mid)<<64)|y.lo);
        hi+=y.hi+(z<x);lo=U(z);mid=U(z>>64);
    }
    inline void sub(Word y){
        W x=(W(mid)<<64)|lo;
        W z=x-((W(y.mid)<<64)|y.lo);
        hi-=y.hi+(z>x);lo=U(z);mid=U(z>>64);
    }
    bool read(mpz_srcptr z){
        if(mpz_sizeinbase(z,2)>136)return false;
        static_assert(GMP_NUMB_BITS==64,"64-bit GMP limbs");
        const mp_limb_t* a=z->_mp_d;
        int size=mpz_size(z);
        Word v{size>0?a[0]:0,size>1?a[1]:0,size>2?a[2]:0};
        *this={};
        if(mpz_sgn(z)<0)sub(v);else *this=v;
        return true;
    }
};
inline V rep(U x){return _mm512_set1_epi64(x);}
inline V trim(V x,V p){return _mm512_min_epu64(x,x-p);}
inline V reduce(V x,V y,V z,V p,V c,V c2){
    // x + y*2^60 + z*2^120 = x + y*c + z*c^2 mod p.
    // 0<=x,y<2^60, |z|<2^19, c<2^20. Split y at bit 32.
    V lo=_mm512_mul_epu32(y,c);
    V hi=_mm512_mul_epu32(_mm512_srli_epi64(y,32),c);
    V v=x+p+_mm512_mullo_epi64(z,c2)+lo;
    v+=_mm512_slli_epi64(hi&rep((1ULL<<28)-1),32);
    v+=_mm512_mul_epu32(_mm512_srli_epi64(hi,28),c);
    // Adding p removes the possible negative contribution. v < 3.51p.
    return trim(trim(v,p+p),p);
}
inline int emit(const Word* mono,const std::vector<std::array<int,6>>& basis,
                int N,const U* ps,int np,U* dst,size_t stride){
    if((N&7)||np<=0)return 30;
    for(int t=0;t<np;t++)if(ps[t]>=B||B-ps[t]>=(1ULL<<20))return 31;
    constexpr int block=512;
    alignas(64) U xs[block],ys[block],zs[block];
    for(int first=0;first<N;first+=block){
        int count=std::min(block,N-first);
        for(int i=0;i<count;i++){
            Word v{};
            auto& row=basis[first+i];
            for(int j=0;j<3;j++)if(row[j]>=0)v.add(mono[row[j]]);
            for(int j=3;j<6;j++)if(row[j]>=0)v.sub(mono[row[j]]);
            xs[i]=v.lo&mask;ys[i]=(v.lo>>60)|((v.mid&((1ULL<<56)-1))<<4);
            U high=(v.mid>>56)|(v.hi<<8);
            if(high+(1ULL<<19)>=(1ULL<<20))return 32;
            zs[i]=high;
        }
        for(int t=0;t<np;t++){
            U c=B-ps[t];
            V pv=rep(ps[t]),cv=rep(c),c2=rep(c*c);
            auto out=dst+size_t(t)*stride+first;
            for(int i=0;i<count;i+=8){
                V v=reduce(_mm512_load_si512(xs+i),_mm512_load_si512(ys+i),_mm512_load_si512(zs+i),pv,cv,c2);
                _mm512_storeu_si512(out+i,v);
            }
        }
    }
    return 0;
}
}

// Center packed public evaluation-key coefficients modulo W once. Compute
// residues for eight different primes at each SIMD instruction. The caller
// passes disjoint index ranges; no intermediate copy of key rows is needed.
#include <algorithm>
#include <cstdint>
#include <cstring>
#include <gmp.h>
#include <immintrin.h>
using U=uint64_t;
using Wide=__uint128_t;
using V=__m512i;
namespace {
static_assert(GMP_NUMB_BITS==64 && sizeof(mp_limb_t)==8,"64-bit GMP limbs required");
struct Integer {mpz_t x;Integer(){mpz_init(x);}~Integer(){mpz_clear(x);}};
constexpr U B=U(1)<<60,mask=B-1,B30=U(1)<<30;
inline V rep(U x){return _mm512_set1_epi64(x);}
inline V trim(V x,V p){return _mm512_min_epu64(x,x-p);}
struct alignas(64) Row{V x,y;};
template<int K> struct Tables {
    Row factor[60][K];
    V modulus[K],gap[K];
    int size;
    bool init(const U* ps,int len,int count){
        if(count<1||count>60||len>(K*8)||len<1)return false;
        size=count;
        for(int j=0;j<8*K;j++){
            U p=ps[std::min(j,len-1)];if(p>=B||B-p>=1ULL<<20)return false;
            reinterpret_cast<U*>(modulus)[j]=p;
            reinterpret_cast<U*>(gap)[j]=B-p;
            U v=1;
            for(int i=0;i<count;i++){
                reinterpret_cast<U*>(&factor[i][j/8].x)[j%8]=v&(B30-1);
                reinterpret_cast<U*>(&factor[i][j/8].y)[j%8]=v>>30;
                v=(Wide(v)<<28)%p;
            }
        }
        return true;
    }
    void residues(const U* words,bool neg,U* out,size_t stride,int np)const{
        V low[K],high[K];
        #pragma GCC unroll 4
        for(int j=0;j<K;j++)low[j]=high[j]=rep(0);
        // At most 60 terms < 2^58 are accumulated, including the low
        // and the high halves independently. The sum is below 2^64.
        for(int r=0;r<size;r++){
            int s=r*28,i=s>>6,q=s&63;
            U w=words[i]>>q;if(q>36)w|=words[i+1]<<(64-q);
            V x=rep(w&0xfffffff);
            #pragma GCC unroll 4
            for(int j=0;j<K;j++){
                low[j]+=_mm512_mul_epu32(x,factor[r][j].x);
                high[j]+=_mm512_mul_epu32(x,factor[r][j].y);
            }
        }
        alignas(64) U result[K*8];
        #pragma GCC unroll 4
        for(int j=0;j<K;j++){
            V p=modulus[j];
            V z=(low[j]&rep(mask))+_mm512_slli_epi64(high[j]&rep(B30-1),30);
            V t=_mm512_srli_epi64(low[j],60)+_mm512_srli_epi64(high[j],30);
            // The carry is below 2^35 and 2^60-p<2^20, hence z<3p.
            z+=_mm512_mullo_epi64(t,gap[j]);
            z=trim(trim(z,p),p);
            if(neg)z=trim(p-z,p);
            _mm512_store_si512(result+j*8,z);
        }
        for(int j=0;j<np;j++)out[j*stride]=result[j];
    }
};
template<int K>
int convert(const unsigned char*const*raw,size_t width,size_t step,int groups,mpz_srcptr W,
               const U* primes,int np,U* out,size_t first,size_t stop){
    Tables<K> table;
    Integer half,z;
    mpz_sub_ui(half.x,W,1);mpz_fdiv_q_2exp(half.x,half.x,1);
    int bits=mpz_sizeinbase(W,2);
    if(!table.init(primes,np,(bits+27)/28))return 4;
    size_t n=groups*step;
    size_t g=first/step;
    if(!raw[g])return 5;
    const unsigned char *src=raw[g]+(first-g*step)*width;
    for(size_t i=first;i<stop;i++,src+=width){
        if(i==(g+1)*step){g++;if(!raw[g])return 5;src=raw[g];}
        U a[34]={};
        std::memcpy(a,src,width);
        mpz_import(z.x,(width+7)/8,-1,8,-1,0,a);
        if(mpz_cmp(z.x,W)>=0)mpz_mod(z.x,z.x,W);
        if(mpz_cmp(z.x,half.x)>0)mpz_sub(z.x,z.x,W);
        int len=mpz_size(z.x);
        if(len>32)return 6;
        // Copy the magnitude instead of reading over GMP's allocated size.
        std::copy_n(z.x->_mp_d,len,a);
        std::fill(a+len,a+34,0);
        table.residues(a,mpz_sgn(z.x)<0,out+i,n,np);
    }
    return 0;
}
}
extern "C" int rs_key_batch(const unsigned char*const*rows,size_t width,size_t step,int groups,
                       const char* modulus,const U* primes,int np,U* out,size_t first,size_t stop){
    if(!width||width>256||!step||groups<1||np<1||np>24||first>=stop||stop>step*groups||!rows||!out)return 1;
    Integer W;
    if(mpz_set_str(W.x,modulus,10)||mpz_cmp_ui(W.x,2)<0)return 2;
    if(np<=8)return convert<1>(rows,width,step,groups,W.x,primes,np,out,first,stop);
    if(np<=16)return convert<2>(rows,width,step,groups,W.x,primes,np,out,first,stop);
    return convert<3>(rows,width,step,groups,W.x,primes,np,out,first,stop);
}

// Unsigned little-endian bytes on disk -> centered mod W -> residues.
// 64-bit GMP limbs, up to 32 limbs per integer, auxiliary moduli below 2^60.
#include <gmp.h>
#include <cstring>
#include <cstdint>
#include <vector>
using U=uint64_t;
using Wide=__uint128_t;
static_assert(GMP_NUMB_BITS==64 && sizeof(mp_limb_t)==8,"64-bit limbs required");
struct Int { mpz_t x; Int(){mpz_init(x);} ~Int(){mpz_clear(x);} };
extern "C" int rows_native(const unsigned char *raw,size_t width,size_t n,const char* modulus,
                 const U* p,int np,U *out,size_t first,size_t last) {
    if(!width||width>256||np<1||np>128||first>=last||last>n)return 1;
    Int mod,half,z;
    if(mpz_set_str(mod.x,modulus,10)||mpz_cmp_ui(mod.x,2)<0)return 2;
    mpz_fdiv_q_2exp(half.x,mod.x,1);
    // x > floor((W-1)/2) must be shifted by W, including the even-modulus tie.
    if(mpz_even_p(mod.x))mpz_sub_ui(half.x,half.x,1);
    U powers[128][32];
    for(int j=0;j<np;++j){
        if(p[j]<2||p[j]>=(U(1)<<60))return 3;
        powers[j][0]=1;
        for(int i=1;i<32;++i)powers[j][i]=(Wide(powers[j][i-1])<<64)%p[j];
    }
    for(size_t idx=first;idx<last;++idx) {
        U limbs[32]={};
        std::memcpy(limbs,raw+idx*width,width);
        mpz_import(z.x,(width+7)/8,-1,8,-1,0,limbs);
        if(mpz_cmp(z.x,mod.x)>=0)mpz_mod(z.x,z.x,mod.x);
        if(mpz_cmp(z.x,half.x)>0)mpz_sub(z.x,z.x,mod.x);
        const int len=mpz_size(z.x);
        if(len>32)return 4;
        const mp_limb_t *v=z.x[0]._mp_d; // GMP 6.0 compatibility, read-only magnitude
        const bool neg=mpz_sgn(z.x)<0;
        for(int j=0;j<np;++j) {
            const U *table=powers[j];
            Wide a=0,b=0;
            // Each partial sum has at most 16 products below 2^124.
            for(int i=0;i<len/2;++i)a+=Wide(v[i])*table[i];
            for(int i=len/2;i<len;++i)b+=Wide(v[i])*table[i];
            Wide sum=a+b;
            U r=sum%p[j];
            if(sum<a){r+=table[2];if(r>=p[j])r-=p[j];}
            out[size_t(j)*n+idx]=(neg&&r)?p[j]-r:r;
        }
    }
    return 0;
}

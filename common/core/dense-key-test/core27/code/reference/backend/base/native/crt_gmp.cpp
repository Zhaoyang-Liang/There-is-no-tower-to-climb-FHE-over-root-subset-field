#include <gmp.h>
#include <cstdint>
#include <cstring>
#include <vector>
#include <climits>

struct Zs {
  std::vector<__mpz_struct> z;
  explicit Zs(size_t n):z(n){for(auto &v:z)mpz_init(&v);}
  ~Zs(){for(auto &v:z)mpz_clear(&v);}
  mpz_ptr operator[](size_t i){return &z[i];}
};
static_assert(sizeof(unsigned long)>=sizeof(uint64_t),"64 bit GMP limbs required");

extern "C" int crt_residues(const uint8_t*input,int width,size_t n,
                             const uint64_t*primes,size_t count,uint64_t*output){
  if(width<1||!n||!count)return 1;
  try {
    Zs t(2);mpz_set_ui(t[1],1);mpz_mul_2exp(t[1],t[1],8*width);
    for(size_t j=0;j<count;++j)if(primes[j]<2)return 2;
    for(size_t i=0;i<n;++i){
      const uint8_t*p=input+i*width;mpz_import(t[0],width,-1,1,0,0,p);
      if(p[width-1]&128)mpz_sub(t[0],t[0],t[1]);
      for(size_t j=0;j<count;++j)output[j*n+i]=mpz_fdiv_ui(t[0],primes[j]);
    }
    return 0;
  }catch(...){return 9;}
}

extern "C" int crt_reconstruct(const uint64_t*residues,size_t n,
    const uint64_t*primes,size_t count,const uint8_t*boundbytes,int boundwidth,
    const uint8_t*qbytes,int qwidth,uint8_t*output,int width){
  if(!n||!count||boundwidth<1||qwidth<1||width<1)return 1;
  try {
    Zs t(10),weights(count);
    auto M=t[0],half=t[1],bound=t[2],q=t[3],qhalf=t[4],value=t[5],tmp=t[6],p=t[7],inverse=t[8],twos=t[9];
    mpz_import(bound,boundwidth,-1,1,0,0,boundbytes);mpz_import(q,qwidth,-1,1,0,0,qbytes);
    mpz_set_ui(M,1);
    for(size_t j=0;j<count;++j){if(primes[j]<2)return 2;mpz_mul_ui(M,M,primes[j]);}
    mpz_mul_ui(tmp,bound,2);if(mpz_cmp(M,tmp)<=0)return 3;
    mpz_fdiv_q_2exp(half,M,1);mpz_sub_ui(qhalf,q,1);mpz_fdiv_q_2exp(qhalf,qhalf,1);
    mpz_set_ui(twos,1);mpz_mul_2exp(twos,twos,8*width);
    for(size_t j=0;j<count;++j){
      mpz_divexact_ui(weights[j],M,primes[j]);mpz_set_ui(p,primes[j]);
      if(!mpz_invert(inverse,weights[j],p))return 4;
      mpz_mul(weights[j],weights[j],inverse);
    }
    for(size_t i=0;i<n;++i){
      mpz_set_ui(value,0);
      for(size_t j=0;j<count;++j){
        if(residues[j*n+i]>=primes[j])return 5;
        mpz_addmul_ui(value,weights[j],residues[j*n+i]);
      }
      mpz_mod(value,value,M);if(mpz_cmp(value,half)>0)mpz_sub(value,value,M);
      if(mpz_cmpabs(value,bound)>0)return 6;
      if(mpz_sgn(q)>0){mpz_mod(value,value,q);if(mpz_cmp(value,qhalf)>0)mpz_sub(value,value,q);}
      if(mpz_sgn(value)<0)mpz_add(value,value,twos);
      if(mpz_sgn(value)<0||mpz_sizeinbase(value,2)>size_t(8*width))return 7;
      uint8_t*out=output+i*width;std::memset(out,0,width);size_t written=0;
      mpz_export(out,&written,-1,1,0,0,value);
    }
    return 0;
  }catch(...){return 9;}
}

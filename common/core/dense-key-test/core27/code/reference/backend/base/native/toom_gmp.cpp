#include <gmp.h>
#include <cstdint>
#include <cstring>
#include <vector>
#include <algorithm>

struct Integers{
  std::vector<__mpz_struct> values;
  Integers(size_t n,size_t bits=128):values(n){for(auto&v:values)mpz_init2(&v,bits);}
  ~Integers(){for(auto&v:values)mpz_clear(&v);}
  mpz_ptr operator[](size_t i){return &values[i];}
  Integers(const Integers&)=delete;Integers&operator=(const Integers&)=delete;
};
static void read_signed(mpz_ptr z,const uint8_t*p,size_t width,mpz_srcptr modulus2){
  mpz_import(z,width,-1,1,0,0,p);if(p[width-1]&128)mpz_sub(z,z,modulus2);
}
static void write_centered(uint8_t*p,size_t width,mpz_srcptr value,mpz_srcptr q,mpz_srcptr half,mpz_srcptr modulus2,mpz_ptr tmp){
  mpz_mod(tmp,value,q);if(mpz_cmp(tmp,half)>0)mpz_sub(tmp,tmp,q);
  if(mpz_sgn(tmp)<0)mpz_add(tmp,tmp,modulus2);
  std::memset(p,0,width);size_t count=0;mpz_export(p,&count,-1,1,0,0,tmp);
}

extern "C" int toom_evaluate(const uint8_t*input,uint8_t*output,int degree_count,int columns,
                             const int64_t*points,int point_count,int width,const uint8_t*qbytes,int qwidth){
  if(degree_count<1||columns<1||point_count<1||width<1||qwidth<1)return 1;
  try{
    Integers t(5,8*width+64);auto q=t[0],half=t[1],modulus2=t[2],value=t[3],tmp=t[4];
    mpz_import(q,qwidth,-1,1,0,0,qbytes);if(mpz_cmp_ui(q,1)<=0)return 2;
    mpz_fdiv_q_2exp(half,q,1);mpz_set_ui(modulus2,1);mpz_mul_2exp(modulus2,modulus2,8*width);
    Integers coefficients(size_t(degree_count)*columns,8*width+64);
    for(int j=0;j<degree_count;++j)for(int c=0;c<columns;++c){size_t i=size_t(j)*columns+c;read_signed(coefficients[i],input+i*width,width,modulus2);}
    for(int j=0;j<point_count;++j)for(int c=0;c<columns;++c){
      mpz_set_ui(value,0);
      for(int d=degree_count-1;d>=0;--d){mpz_mul_si(value,value,points[j]);mpz_add(value,value,coefficients[size_t(d)*columns+c]);}
      write_centered(output+(size_t(j)*columns+c)*width,width,value,q,half,modulus2,tmp);
    }
    return 0;
  }catch(...){return 9;}
}

extern "C" int toom_interpolate(const uint8_t*input,uint8_t*output,int count,int columns,int first,
                                int width,const uint8_t*qbytes,int qwidth){
  if(count<1||columns<1||width<1||qwidth<1)return 1;
  try{
    Integers t(6,16*width+2*count+64);auto q=t[0],half=t[1],modulus2=t[2],factorial=t[3],tmp=t[4],write_tmp=t[5];
    mpz_import(q,qwidth,-1,1,0,0,qbytes);if(mpz_cmp_ui(q,1)<=0)return 2;
    mpz_fdiv_q_2exp(half,q,1);mpz_set_ui(modulus2,1);mpz_mul_2exp(modulus2,modulus2,8*width);
    Integers differences(size_t(count)*columns,8*width+2*count+64);
    Integers newton(size_t(count)*columns,8*width+64),out(size_t(count)*columns,8*width+10*count+64),inverse(count,8*width+64);
    mpz_set_ui(factorial,1);
    for(int j=0;j<count;++j){if(j)mpz_mul_ui(factorial,factorial,j);if(!mpz_invert(inverse[j],factorial,q))return 3;}
    for(size_t i=0;i<size_t(count)*columns;++i)read_signed(differences[i],input+i*width,width,modulus2);
    for(int j=0;j<count;++j){
      for(int c=0;c<columns;++c){
        mpz_mul(tmp,differences[c],inverse[j]);mpz_mod(newton[size_t(j)*columns+c],tmp,q);
        if(mpz_cmp(newton[size_t(j)*columns+c],half)>0)mpz_sub(newton[size_t(j)*columns+c],newton[size_t(j)*columns+c],q);
      }
      for(int d=0;d<count-j-1;++d)for(int c=0;c<columns;++c)
        mpz_sub(differences[size_t(d)*columns+c],differences[size_t(d+1)*columns+c],differences[size_t(d)*columns+c]);
    }
    for(int c=0;c<columns;++c)mpz_set(out[c],newton[size_t(count-1)*columns+c]);
    int length=1;
    for(int j=count-2;j>=0;--j,++length){
      for(int c=0;c<columns;++c){
        mpz_set(out[size_t(length)*columns+c],out[size_t(length-1)*columns+c]);
        for(int d=length-1;d>0;--d){
          mpz_mul_si(tmp,out[size_t(d)*columns+c],first+j);
          mpz_sub(out[size_t(d)*columns+c],out[size_t(d-1)*columns+c],tmp);
        }
        mpz_mul_si(tmp,out[c],first+j);mpz_sub(out[c],newton[size_t(j)*columns+c],tmp);
      }
    }
    for(size_t i=0;i<size_t(count)*columns;++i)write_centered(output+i*width,width,out[i],q,half,modulus2,write_tmp);
    return 0;
  }catch(...){return 9;}
}

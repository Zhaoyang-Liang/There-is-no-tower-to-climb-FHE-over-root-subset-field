#include <cstdint>
#include <vector>
#include <algorithm>
using U=uint64_t;using W=__uint128_t;
static U power(U a,U n,U p){U z=1;for(;n;n>>=1,a=W(a)*a%p)if(n&1)z=W(z)*a%p;return z;}
static inline U add(U a,U b,U p){U z=a+b;return z>=p?z-p:z;}
static inline U sub(U a,U b,U p){return a>=b?a-b:a+p-b;}
static inline U neg(U a,U p){return a?p-a:0;}
struct Mult{U w,t,p;Mult(U v,U prime):w(v),t((W(v)<<64)/prime),p(prime){}
  U operator()(U a)const{U h=(W(a)*t)>>64,r=a*w-h*p;return r>=p?r-p:r;}};
static int choose3(int n){return n*(n-1)*(n-2)/6;}
struct Index{
  int n,total;std::vector<int>offset;
  Index(int dim):n(dim),total(choose3(dim)),offset(dim*dim){
    for(int a=0;a<n;++a)for(int b=a+1;b<n;++b)
      offset[a*n+b]=total-choose3(n-a)+(b-a-1)*(2*n-a-b-2)/2-b-1;}
  int operator()(int a,int b,int c)const{return offset[a*n+b]+c;}
  int sorted(int a,int b,int c,int& sign)const{
    sign=1;if(a>b){std::swap(a,b);sign=-sign;}if(b>c){std::swap(b,c);sign=-sign;}if(a>b){std::swap(a,b);sign=-sign;}
    return (*this)(a,b,c);}
};
static int sym(const Index&I,int a,int b,int c){
  if(a>b)std::swap(a,b);if(b>c)std::swap(b,c);if(a>b)std::swap(a,b);
  return I(a,b+1,c+2);
}
static std::vector<int> reversal(int n){std::vector<int>r(n);for(int i=1;i<n;++i)r[i]=(r[i>>1]>>1)|((i&1)*(n>>1));return r;}
#ifdef USE_PLANNED_BUTTERFLIES
#include "packed_plans.hpp"
#else
// Exterior cube of one FFT butterfly. Coordinates contain tensor values on
// strictly increasing triples; orientation signs are handled explicitly.
static void alt_butterfly(std::vector<U>&a,const Index&I,int i,int j,U w,U p){
  Mult M(w,p);
  for(int r=0;r<I.n;++r)if(r!=i&&r!=j)for(int s=r+1;s<I.n;++s)if(s!=i&&s!=j){
    int si,sj,ai=I.sorted(i,r,s,si),aj=I.sorted(j,r,s,sj);
    U x=si>0?a[ai]:neg(a[ai],p),y=M(sj>0?a[aj]:neg(a[aj],p));
    U u=add(x,y,p),v=sub(x,y,p);a[ai]=si>0?u:neg(u,p);a[aj]=sj>0?v:neg(v,p);
  }
  for(int r=0;r<I.n;++r)if(r!=i&&r!=j){int sign,t=I.sorted(i,j,r,sign);U x=M(a[t]);a[t]=neg(add(x,x,p),p);}
}
// Symmetric cube in tensor-value coordinates. Multiplicities 1,2,3 give
// 2x2, 3x3 and 4x4 binomial blocks, respectively.
static void sym_butterfly(std::vector<U>&a,const Index&I,int n,int i,int j,U w,U p){
  Mult M(w,p),M2(W(w)*w%p,p),M3(W(W(w)*w%p)*w%p,p);
  for(int r=0;r<n;++r)if(r!=i&&r!=j)for(int s=r;s<n;++s)if(s!=i&&s!=j){
    int ai=sym(I,i,r,s),aj=sym(I,j,r,s);U x=a[ai],y=M(a[aj]);a[ai]=add(x,y,p);a[aj]=sub(x,y,p);
  }
  for(int r=0;r<n;++r)if(r!=i&&r!=j){
    int ai=sym(I,i,i,r),aj=sym(I,i,j,r),ak=sym(I,j,j,r);
    U x=a[ai],y=M(a[aj]),z=M2(a[ak]),t=add(y,y,p),sum=add(x,z,p);
    a[ai]=add(sum,t,p);a[aj]=sub(x,z,p);a[ak]=sub(sum,t,p);
  }
  int ai=sym(I,i,i,i),aj=sym(I,i,i,j),ak=sym(I,i,j,j),al=sym(I,j,j,j);
  U x=a[ai],y=M(a[aj]),z=M2(a[ak]),t=M3(a[al]),y3=add(add(y,y,p),y,p),z3=add(add(z,z,p),z,p);
  a[ai]=add(add(x,y3,p),add(z3,t,p),p);
  a[aj]=sub(add(x,y,p),add(z,t,p),p);
  a[ak]=add(sub(sub(x,y,p),z,p),t,p);
  a[al]=sub(add(sub(x,y3,p),z3,p),t,p);
}
#endif
static void alt_transform(std::vector<U>&a,const Index&I,U p,U omega,bool inverse,bool reversed){
  int n=I.n;
  if(inverse)omega=power(omega,p-2,p);
  if(!reversed){auto rev=reversal(n);std::vector<U>b(a.size());
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
      int sign,index=I.sorted(rev[i],rev[j],rev[k],sign);U v=a[I(i,j,k)];b[index]=sign>0?v:neg(v,p);}
    a.swap(b);}
  for(int width=2;width<=n;width*=2){U step=power(omega,n/width,p);int h=width/2;
    for(int b=0;b<n;b+=width){U w=1;for(int j=0;j<h;++j,w=W(w)*step%p)alt_butterfly(a,I,b+j,b+j+h,w,p);}}
  if(inverse){Mult M(power(U(n)*n*n%p,p-2,p),p);for(U&v:a)v=M(v);}
}
static void sym_transform(std::vector<U>&a,const Index&I,int n,U p,U omega){
  for(int width=2;width<=n;width*=2){U step=power(omega,n/width,p);int h=width/2;
    for(int b=0;b<n;b+=width){U w=1;for(int j=0;j<h;++j,w=W(w)*step%p)sym_butterfly(a,I,n,b+j,b+j+h,w,p);}}
}
static int reduce_alt(std::vector<U>&a,U*out,int m,U p){
  int n=2*m;Index I(n),O(m);std::fill(out,out+O.total,0);
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
    U value=a[I(i,j,k)];if(!value)continue;
    if(k>2*m-4)return 4;
    int v[3]={i,j,k},cnt[3]={i>=m?2:1,j>=m?2:1,k>=m?2:1};
    for(int ai=0;ai<cnt[0];++ai)for(int aj=0;aj<cnt[1];++aj)for(int ak=0;ak<cnt[2];++ak){
      int choice[3]={ai,aj,ak},t[3],factor=1;
      for(int z=0;z<3;++z){t[z]=v[z];if(v[z]>=m){t[z]=v[z]-m+choice[z];if(!choice[z])factor*=-2;}}
      if(t[0]==t[1]||t[0]==t[2]||t[1]==t[2])continue;
      int sign,index=O.sorted(t[0],t[1],t[2],sign);factor*=sign;
      U term=(U(factor<0?-factor:factor)*value)%p;
      out[index]=factor>0?add(out[index],term,p):sub(out[index],term,p);
    }
  }
  return 0;
}
extern "C" int subset_mul64(const U*x,const U*mono,U*out,int m,U p,U omega){
  if(m<4 || (m&(m-1)) || p>=(U(1)<<61) || p<5)return 1;
#ifdef USE_PLANNED_BUTTERFLIES
  if(m>64)return 7;
#endif
  int n=2*m;if(power(omega,n,p)!=1 || power(omega,m,p)==1)return 2;
  Index I(n),S(n+2),O(m);std::vector<U>a(I.total),b(S.total);auto rev=reversal(n);
  int pos=0;
  for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k,++pos){
    if(x[pos]>=p||mono[pos]>=p)return 3;
    int sign,t=I.sorted(rev[i],rev[j],rev[k],sign);a[t]=sign>0?x[pos]:neg(x[pos],p);
    b[sym(S,rev[k-2],rev[j-1],rev[i])]=mono[pos];
  }
  alt_transform(a,I,p,omega,false,true);sym_transform(b,S,n,p,omega);
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k)
    a[I(i,j,k)]=W(a[I(i,j,k)])*b[S(i,j+1,k+2)]%p;
  std::vector<U>().swap(b);alt_transform(a,I,p,omega,true,false);
  return reduce_alt(a,out,m,p);
}

// Sum two families of products in the Fourier domain. Every row shares its
// exterior transform; each output performs one inverse transform at the end.
// The caller supplies enough CRT primes for an integer bound on the whole sum.
struct Accumulator{
  int m,n;U p,omega;Index I,S;std::vector<int> rev;std::vector<U>z0,z1;
  Accumulator(int dim,U prime,U root):m(dim),n(2*dim),p(prime),omega(root),I(n),S(n+2),rev(reversal(n)),z0(I.total),z1(I.total){}
};
extern "C" void* subset_acc_create(int m,U p,U omega){
  if(m<4||(m&(m-1))||p>=(U(1)<<61)||p<5||power(omega,2*m,p)!=1||power(omega,m,p)==1)return nullptr;
#ifdef USE_PLANNED_BUTTERFLIES
  if(m>64)return nullptr;
#endif
  return new Accumulator(m,p,omega);
}
extern "C" void subset_acc_free(void*h){delete static_cast<Accumulator*>(h);}
extern "C" int subset_acc_add(void*h,const U*x,const U*y0,const U*y1){
  if(!h)return 1;auto&C=*static_cast<Accumulator*>(h);int m=C.m,n=C.n;U p=C.p;
  std::vector<U>a(C.I.total);int pos=0;
  for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k,++pos){
    if(x[pos]>=p||y0[pos]>=p||y1[pos]>=p)return 3;
    int sign,t=C.I.sorted(C.rev[i],C.rev[j],C.rev[k],sign);a[t]=sign>0?x[pos]:neg(x[pos],p);
  }
  alt_transform(a,C.I,p,C.omega,false,true);
  for(int output=0;output<2;++output){
    const U*y=output?y1:y0;auto&z=output?C.z1:C.z0;std::vector<U>b(C.S.total);pos=0;
    for(int i=0;i<m;++i)for(int j=i+1;j<m;++j)for(int k=j+1;k<m;++k,++pos)
      b[sym(C.S,C.rev[k-2],C.rev[j-1],C.rev[i])]=y[pos];
    sym_transform(b,C.S,n,p,C.omega);
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
      int t=C.I(i,j,k);z[t]=add(z[t],W(a[t])*b[C.S(i,j+1,k+2)]%p,p);
    }
  }
  return 0;
}
extern "C" int subset_acc_finish(void*h,U*out0,U*out1){
  if(!h)return 1;auto&C=*static_cast<Accumulator*>(h);
  alt_transform(C.z0,C.I,C.p,C.omega,true,false);alt_transform(C.z1,C.I,C.p,C.omega,true,false);
  int status=reduce_alt(C.z0,out0,C.m,C.p);if(status)return status;
  return reduce_alt(C.z1,out1,C.m,C.p);
}

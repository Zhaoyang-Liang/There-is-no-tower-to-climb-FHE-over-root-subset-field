// k=3, m=74. Length 150=2*3*5*5. Use a strictly larger-than-degree
// transform and keep only strictly increasing frequency triples.
#include "mixed.cpp"
#include <immintrin.h>
#include <cassert>
namespace m74 {
constexpr int m=74,n=150,N=m*(m-1)*(m-2)/6,F=n*(n-1)*(n-2)/6;
using V=__m512i;
inline V rep(U x){return _mm512_set1_epi64(x);}
inline V trim(V a,V b){return _mm512_min_epu64(a,a-b);}
inline V hi(V a){return _mm512_srli_epi64(a,32);}
inline V mul32(V a,V b){return _mm512_mul_epu32(a,b);}
inline V prod(V a,V b){return _mm512_mullo_epi64(a,b);}
// Same bounded Shoup quotient as core27/vec8.hpp. For 0<=a<p, the truncated
// high product misses fewer than 3 units, so 0<=z<4p and two trims suffice.
inline V mul(V a,const Mult& t,V p){
 V b=rep(t.t),bh=hi(b),ah=hi(a);
 V q=mul32(ah,bh)+hi(mul32(ah,b))+hi(mul32(a,bh));
 return trim(trim(prod(a,rep(t.w))-prod(q,p),p+p),p);
}
template<int H,int R>
inline void step(V *y,const Step& st,V p){
 for(int b=0;b<n;b+=H*R)for(int j=0;j<H;j++){
    V a[R],v[R];
    for(int t=0;t<R;t++)a[t]=y[b+j+t*H];
    #pragma GCC unroll 5
    for(int l=0;l<R;l++){
        V s=a[0];const Mult *row=&st.lut[(l*H+j)*(R-1)];
        #pragma GCC unroll 4
        for(int t=1;t<R;t++)s+=mul(a[t],row[t-1],p);
        if constexpr(R==5)s=trim(s,p*4);
        v[l]=trim(trim(s,p+p),p);
    }
    for(int l=0;l<R;l++)y[b+j+l*H]=v[l];
 }
}
inline void line(const Plan &T,V*x,V*y){
 V p=rep(T.p);
 for(int j=0;j<n;j+=2){
    V a=x[T.perm[j]],b=x[T.perm[j+1]];
    y[j]=trim(a+b,p);y[j+1]=trim(a+p-b,p);
 }
 step<2,3>(y,T.steps[1],p);step<6,5>(y,T.steps[2],p);step<30,5>(y,T.steps[3],p);
}
template<bool alt>
void forward(const U *src,const Plan&T,U*dst){
 constexpr int s=alt?74:72, pad=80;
 const U p=T.p;
 static const Index A(m),O(n);
 alignas(64) V x[n]{},y[n];
 // Input dimensions (i,j,k). Batch independent j indices, transform k first.
 Vec t(n*s*pad),mid(s*152+8);
 for(int i=0;i<s;i++)for(int j0=i+alt;j0<s;j0+=8){
    for(int k=0;k<s;k++){
        alignas(64) U a[8]={};
        for(int l=0;l<8&&j0+l<s;l++){
            int j=j0+l;
            if(alt){
                if(k==i||k==j)continue;
                int sign,pos=A.sorted(i,j,k,sign);a[l]=sign==1?src[pos]:neg(src[pos],p);
            }else a[l]=src[sym(A,i,j,k)];
        }
        x[k]=_mm512_load_si512(a);
    }
    line(T,x,y);
    for(int h=0;h<n-2;h++){
        alignas(64) U a[8];_mm512_store_si512(a,y[h]);
        U*buf=t.data()+h*s*pad;
        for(int l=0;l<8&&j0+l<s;l++){
            int j=j0+l;
            buf[i*pad+j]=a[l];buf[j*pad+i]=alt?neg(a[l],p):a[l];
        }
    }
 }
 // Transform i for fixed k frequency, then j for fixed (k,i).
 // The order (k,i,j) is a positive three-cycle.
 for(int h=0;h<n-2;h++){
    const U*buf=t.data()+h*s*pad;
    for(int j=0;j<s;j+=8){
        for(int i=0;i<s;i++)x[i]=_mm512_loadu_si512(buf+i*pad+j);
        line(T,x,y);
        for(int r=h+1;r<n-1;r++){
            alignas(64) U a[8];_mm512_store_si512(a,y[r]);
            for(int l=0;l<8&&j+l<s;l++)mid[(j+l)*152+r]=a[l];
        }
    }
    for(int r=h+1;r<n-1;r+=8){
        for(int j=0;j<s;j++)x[j]=_mm512_loadu_si512(mid.data()+j*152+r);
        line(T,x,y);
        for(int u=r+1;u<n;u++){
            alignas(64) U a[8];_mm512_store_si512(a,y[u]);
            for(int l=0;l<8&&r+l<u;l++)dst[O(h,r+l,u)]=a[l];
        }
    }
 }
}
int finish(const U* spectrum,U p,U w,U*out){
 Plan rev(n,power(w,p-2,p),p);
 constexpr int lim=2*m-3;
 auto z=cube<true>(spectrum,n,rev,lim);
 Mult scale(power(U(n)*n*n%p,p-2,p),p);
 Vec v(choose3(2*m));Index I(2*m),G(lim);
 for(int i=0;i<lim;i++)for(int j=i+1;j<lim;j++)for(int k=j+1;k<lim;k++)v[I(i,j,k)]=scale(z[G(i,j,k)]);
 return reduce_alt(v,out,m,p);
}
bool ok(U p,U w){
 return p<(U(1)<<60)&&power(w,n,p)==1&&power(w,n/2,p)!=1&&power(w,n/3,p)!=1&&power(w,n/5,p)!=1;
}
extern "C" int verify74(U p,U w,const U*x){
 if(!ok(p,w))return 1;
 Plan T(n,w,p);
 Vec y(F);
 forward<true>(x,T,y.data());if(y!=cube<true>(x,m,T,n))return 2;
 forward<false>(x,T,y.data());if(y!=cube<false>(x,m-2,T,n))return 3;
 return 0;
}
// x = balanced digit rows in Schur coordinates. y = key rows in monomial coordinates.
// Multiple rows accumulate in 128 bits before modular reduction.
extern "C" int dot74(U p,U w,const U*x,const U*y,int rows,int lanes,U*acc){
 if(!ok(p,w)||rows<1||rows>216||lanes<1||lanes>2)return 1;
 Plan T(n,w,p);Vec a(lanes*F),b(F);
 std::vector<W> sum(2*lanes*F);
 for(int r=0;r<rows;r++){
    for(int h=0;h<lanes;h++)forward<true>(x+(r*lanes+h)*N,T,a.data()+h*F);
    for(int j=0;j<2;j++){
        forward<false>(y+(r*2+j)*N,T,b.data());
        for(int h=0;h<lanes;h++){
            W *z=sum.data()+(2*h+j)*F;
            for(int f=0;f<F;f++)z[f]+=W(a[h*F+f])*b[f];
        }
    }
 }
 for(int i=0;i<2*lanes*F;i++)acc[i]=add(acc[i],U(sum[i]%p),p);
 return 0;
}
extern "C" int finish74(U p,U w,const U*x,U*y){
 if(!ok(p,w))return 1;
 return finish(x,p,w,y);
}
// Raw products: left Schur, right monomial. Sum up to eight pairs.
extern "C" int raw74(U p,U w,const U*x,const U*y,int count,int plain,U*out){
 if(!ok(p,w)||count<1||count>8)return 1;
 Plan T(n,w,p);Vec a(F),b(F),c(F),d(F),z(F);
 std::vector<W> sum(3*F);
 for(int j=0;j<count;j++){
   forward<true>(x+j*2*N,T,a.data());
   forward<true>(x+(j*2+1)*N,T,b.data());
   forward<false>(y+j*2*N,T,c.data());
   if(!plain)forward<false>(y+(j*2+1)*N,T,d.data());
   for(int f=0;f<F;f++){
     sum[f]+=W(a[f])*c[f];
     sum[F+f]+=W(b[f])*c[f]+W(a[f])*d[f];
     sum[2*F+f]+=W(b[f])*d[f];
   }
 }
 for(int j=0;j<3;j++){
    if(j==2&&plain){std::fill(out+2*N,out+3*N,0);break;}
    for(int f=0;f<F;f++)z[f]=sum[j*F+f]%p;
    if(finish(z.data(),p,w,out+j*N))return 2;
 }
 return 0;
}
}

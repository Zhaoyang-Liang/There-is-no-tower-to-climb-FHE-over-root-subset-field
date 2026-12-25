// Exact 48 by 48 products in two floating-point FMAs. No floating-point
// summation. Both integer columns are added modulo 2^64.
#define rs_first_direct old_first_direct
#include "port/direct74.cpp"
#undef rs_first_direct
#include <immintrin.h>
#include <cstring>
namespace radix51 {
constexpr int m=74,N=64824,L=m*(m-1)/2,K=4*m;
using V=__m512d;using I=__m512i;
static inline V rep(double x){return _mm512_set1_pd(x);}
constexpr double B0=0x1.8p+52,B1=0x1.8p+103;
static U bits(double x){U v;__builtin_memcpy(&v,&x,8);return v;}
struct Geometry {
    int z[L][m];
    Geometry(){
        Index a(m);
        for(int u=0,t=0;u<m;u++)for(int v=u+1;v<m;v++,t++){
            for(int j=0;j<m;j++){
                int k=0,s=1;
                if(j!=u&&j!=v){k=a.sorted(j,u,v,s)+1;}
                z[t][j]=s*k;
            }
        }
    }
};
static const Geometry& map(){static const Geometry v;return v;}
struct Matrix {
    U p,inv;int n;
    alignas(64) double coeff[(m+6)*K];
    Matrix(int ni,U p,const int64_t*mat):p(p),inv(1),n(ni*m){
        for(int j=0;j<6;j++)inv*=2-p*inv;
        inv=0-inv;
        U R=(W(1)<<64)%p;Mult lift(R,p);
        for(int h=0;h<ni;h++)for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            const int64_t*a=mat+2*m*m*h+i*m+j;
            coeff[i*n+h*m+j]=double(lift(direct::residue(direct::I(*a)+a[m*m],p)));
        }
        std::fill_n(coeff+n*m,6*n,0.);
    }
    inline U reduce(U hi,U lo)const{
        W v=(W(hi)<<51)+int64_t(lo);
        U t=U(v)*inv;
        U z=U((v+W(t)*p)>>64);
        return z>=p?z-p:z;
    }
    template<int A,int B> inline void tile(int at,int end,const double*src,U*out)const{
        constexpr int d=8*B;
        const I H=_mm512_set1_epi64(-bits(B1)*n),L=_mm512_set1_epi64(-bits(B0)*n);
        V h=rep(B1),both=rep(B1+B0);
        for(int i=0;i<m;i+=A){
            I hi[A*B],lo[A*B];
            for(int j=0;j<A*B;j++){hi[j]=H;lo[j]=L;}
            for(int k=0;k<n;k++){
                V x[B];
                #pragma GCC unroll 6
                for(int j=0;j<B;j++)x[j]=_mm512_load_pd(src+d*k+8*j);
                #pragma GCC unroll 6
                for(int a=0;a<A;a++){
                    V y=rep(coeff[(i+a)*n+k]);
                    #pragma GCC unroll 6
                    for(int j=0;j<B;j++){
                        V r=_mm512_fmadd_pd(x[j],y,h);
                        V u=_mm512_fmadd_pd(x[j],y,both-r);
                        hi[a*B+j]+=_mm512_castpd_si512(r);
                        lo[a*B+j]+=_mm512_castpd_si512(u);
                    }
                }
            }
            for(int a=0;a<A&&i+a<m;a++)for(int j=0;j<B;j++){
                alignas(64) U x[8],y[8];
                _mm512_store_si512(x,hi[a*B+j]);_mm512_store_si512(y,lo[a*B+j]);
                for(int b=0;b<8&&at+8*j+b<end;b++)out[(at+8*j+b)*m+i+a]=reduce(x[b],y[b]);
            }
        }
    }
    template<int A,int B> void run(const U*src,U*out,int start,int stop)const{
        constexpr int stride=8*B;
        alignas(64) double block[K*stride]{};
        const auto&layout=map();
        for(int t=start;t<stop;t+=stride){
            for(int l=0;l<stride&&t+l<stop;l++){
                const int*idx=layout.z[t+l];
                for(int k=0;k<m;k++){
                    int u=idx[k];
                    for(int h=0;h<n/m;h++){
                        const U*v=src+h*N;
                        // Each coordinate is nonnegative and smaller than p.
                        U y=u>0?v[u-1]:u<0?neg(v[-u-1],p):0;
                        block[(k+m*h)*stride+l]=double(y);
                    }
                }
            }
            tile<A,B>(t,stop,block,out);
        }
    }
};
}
#ifndef R51_A
#define R51_A 4
#define R51_B 2
#endif
extern "C" int prepare48(){return int(radix51::map().z[0][0]);}
extern "C" int rs_first_direct(int m,int ni,U p,const int64_t*mat,const U*src,U*out,int first,int stop){
    if(m!=74||ni<1||ni>4||p<(U(1)<<47)||p>=(U(1)<<48)||!(p&1)||
       first<0||first>=stop||stop>radix51::L||_MM_GET_ROUNDING_MODE()!=_MM_ROUND_NEAREST)return 1;
    radix51::Matrix a(ni,p,mat);
    a.run<R51_A,R51_B>(src,out,first,stop);
    return 0;
}

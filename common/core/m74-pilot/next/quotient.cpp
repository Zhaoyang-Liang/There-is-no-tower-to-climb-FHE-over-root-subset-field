// Checked CRT quotient with a short fixed-point interval. Only residue
// arrays and small integer corrections cross the three passes.
#include <array>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <cassert>
#include <omp.h>
namespace qt {
using U=uint64_t;
using I=int64_t;
using W=__uint128_t;
constexpr int m=74,N=64824,extent=4*N,chunk=2048;
constexpr I one=I(1)<<58;
constexpr I half=one/2;
struct Basis {
    struct Triple {int id,u,v,w,x,y;};
    std::array<std::vector<Triple>,214> planes;
    static int rank(int a,int b,int c){
        if(a>b)std::swap(a,b);
        if(b>c)std::swap(b,c);
        if(a>b)std::swap(a,b);
        if(a<0||c>m-3)return N;
        return N-(m-a)*(m-a-1)*(m-a-2)/6+(b-a)*(2*m-a-b-3)/2+c-b;
    }
    Basis(){
        int count=0;
        for(int a=0;a<=m-3;a++)for(int b=a;b<=m-3;b++)for(int c=b;c<=m-3;c++){
             int j=rank(a,b,c);
             assert(count++==j);
             planes[a+b+c].push_back({j,rank(a-1,b-1,c+2),rank(a-2,b+1,c+1),
                       rank(a,b-1,c+1),rank(a-1,b+1,c),rank(a-2,b,c+2)});
        }
        assert(count==N);
    }
};
inline const Basis& matrix(){static const Basis v;return v;}
struct Field {
    U p,neg,recip;
    int shift;
    void init(U q){
        p=q;U u=1;for(int i=0;i<6;i++)u*=2-u*p;
        neg=U(0)-u;
        int h=63-__builtin_clzll(p);
        recip=(W(1)<<(64+h))/p;
        shift=64+h-58;
    }
    // The input is a sum of at most 32 products, each smaller than
    // p*2^60. The quotient of a Montgomery reduction lies below 3p.
    inline U red(W a)const{
        U b=U(a)*neg;
        U v=U((a+W(b)*p)>>64);
        if(v>=p)v-=p;
        return v>=p?v-p:v;
    }
    inline U frac(U a)const{return U((W(a)*recip)>>shift);}
    inline U plus(U x,U y)const{U v=x+y;return v>=p?v-p:v;}
};
extern "C" int start(){
    return int(matrix().planes.size());
}
// Rows in 'drivers' contain the unscaled constant and the Montgomery
// multipliers. Input order is the surviving primes followed by the tail.
extern "C" int quotient(int kept,int tail,int n,int post,int threads,
           const U**src,const U*primes,const U*drivers,U margin,
           U*alpha,I*frac,I*center,int8_t*corr,U*dst){
    if(kept<=0||tail<=0||n<1||n+post+tail>32||tail>16||post<0||
       kept+tail>40||margin>=U(half)||threads<1||threads>48)return 2;
    Field f[40];
    for(int j=0;j<kept+tail;j++){
        if(primes[j]<113||primes[j]>=(U(1)<<60)||!(primes[j]&1))return 2;
        f[j].init(primes[j]);
    }
    const auto&basis=matrix();
    const int width=n+post+tail+1,sections=(extent+chunk-1)/chunk;
    unsigned ambiguous=0;
    // A row is a complete residue array. Give a worker a range of
    // coefficients so that its fractional sum is local throughout.
    #pragma omp parallel num_threads(threads) reduction(|:ambiguous)
    {
        #pragma omp for schedule(static)
        for(int h=0;h<sections;h++){
            int first=chunk*h,stop=std::min(first+chunk,extent);
            std::fill(frac+first,frac+stop,I(0));
            for(int j=0;j<tail;j++){
                int r=kept+j;const U*row=drivers+r*width;
                const Field&g=f[r];
                for(int k=first;k<stop;k++){
                    W a=0;
                    for(int i=0;i<n;i++)a+=W(src[i][r*extent+k])*row[1+i];
                    U x=g.red(a);
                    if(k==0||k==2*N)x=g.plus(x,row[0]);
                    alpha[j*extent+k]=x;
                    frac[k]+=g.frac(x);
                }
            }
        }
        // The inverse Vandermonde stencil preserves total degree.
        // Each plane has its own topological order and no cross-plane
        // references. The sentinel at N is initialized before this call.
        #pragma omp for schedule(static,1)
        for(int task=0;task<4*214;task++){
            int lane=task/214;
            I* z=center+lane*(N+1);
            for(auto row:basis.planes[task%214]){
                int at=lane*N+row.id;
                I y=frac[at]-z[row.u]-z[row.v]+z[row.w]+z[row.x]+z[row.y];
                I k=(y+half)>>58; // arithmetic shift, with ties rounded up
                I a=y-one*k;
                z[row.id]=a;corr[at]=int8_t(k);
                ambiguous|=(U(half-(a<0?-a:a))<=margin);
            }
        }
        #pragma omp for schedule(static)
        for(int id=0;id<sections*kept;id++){
            int j=id/sections,first=chunk*(id%sections),stop=std::min(first+chunk,extent);
            const U*row=drivers+j*width;
            const Field&g=f[j];
            for(int k=first;k<stop;k++){
                W a=0;
                for(int i=0;i<n+post;i++)a+=W(src[i][j*extent+k])*row[1+i];
                for(int i=0;i<tail;i++)a+=W(alpha[i*extent+k])*row[1+n+post+i];
                U x=g.red(a);
                if(k==0||k==2*N)x=g.plus(x,row[0]);
                U y=x+g.p+I(corr[k]);
                if(y>=g.p)y-=g.p;
                if(y>=g.p)y-=g.p;
                dst[j*extent+k]=y;
            }
        }
    }
    return ambiguous?8:0;
}
}


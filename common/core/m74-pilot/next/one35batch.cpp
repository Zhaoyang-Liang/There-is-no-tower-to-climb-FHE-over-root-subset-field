// Batched public tensor products. All same-level ciphertext combinations
// reference the same transformed operand. No copies of the input bank.
#include "one35flow.cpp"
#include <omp.h>
namespace one35 {
constexpr int tile=16384,pieces=(F+tile-1)/tile;
static inline Row* ptr(U*a,int i){return reinterpret_cast<Row*>(a+size_t(i)*F);}
struct Clk {
    double t[4],a;
    Clk():a(omp_get_wtime()){}
    inline void lap(int j){double b=omp_get_wtime();t[j]=b-a;a=b;}
};
struct Batch {
    std::vector<Bot> f,r;
    std::vector<Mont> m;
    Batch(int count,const U*ps,const U*roots){
        f.reserve(count);r.reserve(count);m.reserve(count);
        for(int j=0;j<count;j++){
            U p=ps[j],w=roots[j];assert(m74::ok(p,w));
            f.emplace_back(p,w);r.emplace_back(p,power(w,p-2,p));m.emplace_back(p);
        }
    }
};
extern "C" int batch_eval(int nt,int n,int g,int threads,const U*ps,const U*roots,
                const U**bank,const int*id,const U**weights,U*scratch,U*hold,U*out,double*tm) {
    if(n>16||g>4||nt>24||n<1||nt<1||g<1||(size_t(scratch)&63))return 1;
    Batch b(nt,ps,roots);
    int width=2*n;
    const int q=nt*2,rows=q*g;
    U*dst=scratch+size_t(q)*width*F;
    for(int group=0;group<g;group++){
        const int*r=id+18*group;
        if(r[0]<1||r[0]>8)return 2;
        for(int i=0;i<2*r[0];i++)if(r[2+i]<0||r[2+i]>=n)return 3;
    }
    Clk clock;
    #pragma omp parallel num_threads(threads)
    {
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<q*width;t++){
            int k=t/width,i=t%width;
            const U*src=bank[i/2]+(2*k+i%2)*N;
            b.f[k/2].forward<true>(src,ptr(scratch,t));
        }
        #pragma omp single
        clock.lap(0);
        #pragma omp for schedule(dynamic,2)
        for(int a=0;a<rows*pieces;a++){
            int t=a/pieces,first=(a%pieces)*tile,end=std::min(first+tile,F);
            int j=t/(2*g),l=t%2,index=t/2%g;
            const int*r=id+index*18;
            auto&m=b.m[j];const U*inv=weights[j];
            auto base=scratch+size_t(j*2+l)*width*F;
            const U* u[8];const U* v[8];
            for(int h=0;h<r[0];h++){u[h]=base+2*r[2+2*h]*F;v[h]=base+2*r[3+2*h]*F;}
            U*x=hold+size_t(t)*2*F,*y=x+F,*z=dst+size_t(t)*F;
            if(r[0]==1){
                const U*a=u[0],*b=a+F,*c=v[0],*d=c+F;
                auto once=[&](int i,W e,W h,W k){
                    auto scale=[&](W z){U t=m.scale(z,inv[i]);return r[1]&&t?m.p-t:t;};
                    x[i]=scale(e);y[i]=scale(h);z[i]=scale(k);
                };
                if(a==c){
                    for(int i=first;i<end;i++)once(i,W(a[i])*a[i],W(2*a[i])*b[i],W(b[i])*b[i]);
                }else{
                    for(int i=first;i<end;i++)once(i,W(a[i])*c[i],W(b[i])*c[i]+W(a[i])*d[i],W(b[i])*d[i]);
                }
                continue;
            }
            for(int i=first;i<end;i++){
                W e=0,h=0,k=0;
                for(int w=0;w<r[0];w++){
                    U a=u[w][i],b=u[w][i+F],c=v[w][i],d=v[w][i+F];
                    e+=W(a)*c;
                    h+=W(b)*c+W(a)*d;
                    k+=W(b)*d;
                }
                auto scale=[&](W a){U f=m.scale(a,inv[i]);return r[1]&&f?m.p-f:f;};
                x[i]=scale(e);y[i]=scale(h);z[i]=scale(k);
            }
        }
        #pragma omp single
        clock.lap(1);
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<rows;t++)b.r[t/(2*g)].inverse(ptr(dst,t),out+size_t(t)*N);
    }
    clock.lap(2);std::copy_n(clock.t,3,tm);
    return 0;
}
extern "C" int batch_switch_nested(int shortened,int nt,int lanes,int d,int count,int threads,const U*ps,
           const U*roots,const U*digits,const U*key,const U*hold,const U*mu,U*scratch,U*out,double*tm) {
    if(shortened<0||shortened>nt||(d==1&&shortened!=nt)||nt>32||lanes<1||lanes>8||d<1||d>2||count>nt||(size_t(scratch)&63))return 1;
    Batch b(nt,ps,roots);
    const int q=nt*lanes,rows=q*2;
    U*dst=scratch+size_t(q)*d*F;
    U factor[32];
    for(int j=0;j<nt;j++){
        factor[j]=b.m[j].lift(mu[j]);
        if(j>=count&&factor[j])return 2;
    }
    Clk clock;
    #pragma omp parallel num_threads(threads)
    {
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<q*d;t++){
            int prime=t/(lanes*d);
            if(t%d==1 && prime>=shortened)continue;
            b.f[prime].forward<true>(digits+size_t(t)*N,ptr(scratch,t));
        }
        #pragma omp single
        clock.lap(0);
        #pragma omp for schedule(dynamic,2)
        for(int a=0;a<q*pieces;a++){
            int t=a/pieces,j=t/lanes,first=(a%pieces)*tile,end=std::min(first+tile,F);
            const auto&m=b.m[j];
            const U*src=scratch+size_t(t)*d*F;
            const U*k=key+size_t(j)*d*2*F;
            const U*h=factor[j]?hold+size_t(t)*2*F:nullptr;
            U*z=dst+size_t(t)*2*F;
            for(int i=first;i<end;i++){
                W x=W(src[i])*k[i],y=W(src[i])*k[i+F];
                if(d==2&&j<shortened){x+=W(src[i+F])*k[i+2*F];y+=W(src[i+F])*k[i+3*F];}
                if(h){x+=W(h[i])*factor[j];y+=W(h[i+F])*factor[j];}
                z[i]=m.red(x);z[i+F]=m.red(y);
            }
        }
        #pragma omp single
        clock.lap(1);
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<rows;t++)b.r[t/(2*lanes)].inverse(ptr(dst,t),out+size_t(t)*N);
    }
    clock.lap(2);std::copy_n(clock.t,3,tm);
    return 0;
}
extern "C" void touch_public(U*x,size_t n,int threads){
    #pragma omp parallel for num_threads(threads) schedule(static)
    for(size_t i=0;i<n;i+=512)x[i]=0;
}
}

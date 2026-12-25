// Prepare both c0 and c1 from the signed external words without
// materializing a 1584-bit scaled copy or two multiword balanced digits.
#include "quotient.cpp"
#include <memory>
namespace qt {
struct Frac {U lo,hi;};
inline W frac_value(U x,Frac f){return (W(x)*f.hi+U((W(x)*f.lo)>>64))>>6;}
struct Change {
    Basis::Triple a[N];
    Change(){
        const auto&m=matrix();
        for(auto&plane:m.planes)for(auto&r:plane)a[r.id]=r;
    }
    static inline U term(const U*x,const Basis::Triple&r,U p){
        U y=x[r.id]+x[r.u]+x[r.v]+3*p-x[r.w]-x[r.x]-x[r.y];
        if(y>=3*p)y-=3*p;
        if(y>=2*p)y-=2*p;
        return y>=p?y-p:y;
    }
    void forward(const U*src,U*dst,U p)const{
        for(auto&r:a)dst[r.id]=term(src,r,p);
    }
};
inline const Change& change(){static const Change m;return m;}
extern "C" int start_entry(){return change().a[N-1].id;}
template<int width>
void apply(bool direct,bool split,const Field& f,const U*plan,const U*x,const W*q,U*first,U*second){
    const int columns=width+2;
    const U*id=plan+2*columns,*d=direct?plan:split?plan+columns:id;
    const U scale=d[width+1],G=plan[3*columns];
    for(int k=0;k<N;k++){
        const U*row=x+k*width;
        W a=d[width],b=id[width];
        if(direct||split)a+=q[k]*scale;
        #pragma GCC unroll 18
        for(int j=0;j<width;j++){
            U z=row[j]^(j==width-1?U(1)<<63:0);
            a+=W(z)*d[j];
            if(split)b+=W(z)*id[j];
        }
        auto reduce=[&](W x){
            // A sum of full 64-bit words can leave up to 36p after
            // Montgomery division. Use the 48-bit reciprocal once.
            U y=U(x)*f.neg;
            U t=U((x+W(y)*f.p)>>64);
            U q=U((W(t)*f.recip)>>111);
            U r=t-q*f.p;
            return r>=f.p?r-f.p:r;
        };
        U v=reduce(a);
        if(split){
            second[k]=v;
            first[k]=f.plus(reduce(b),f.red(W(v)*G));
        }else first[k]=v;
    }
}
template<int width>
int entry(int stage,int ni,int count,int threads,const U*ps,const Frac*frac,
          const U*plan,const U*src,U*out,U*raw){
    constexpr int cols=width+2;
    const bool paired=stage==1||stage==2;
    const int need[]={1,3,3,2,4,4};
    if(stage<0||stage>5||ni!=need[stage]||count<1||count>48||threads<1||threads>48)return 1;
    const int d=paired?3:(ni+1)/2,shift=stage==1;
    Field f[48];
    for(int i=0;i<count;i++){
        if(ps[i]<(U(1)<<47)||ps[i]>=(U(1)<<48)||!(ps[i]&1))return 2;
        f[i].init(ps[i]);
    }
    const auto&basis=change();
    const int groups=2*ni,ranges=(N+chunk-1)/chunk;
    std::unique_ptr<W[]> scratch(new W[size_t(groups)*N]);
    unsigned bad=0;
    #pragma omp parallel num_threads(threads) reduction(|:bad)
    {
        #pragma omp for schedule(static)
        for(int t=0;t<ranges*groups;t++){
            int i=t/ranges,begin=t%ranges*chunk,end=std::min(N,begin+chunk);
            if(i%2&&(!paired||i>3))continue;
            const Frac*b=frac+(i%2)*(width+1);
            for(int k=begin;k<end;k++){
                const U*x=src+(i*N+k)*width;
                W v=frac_value(1,b[width]);
                #pragma GCC unroll 18
                for(int j=0;j<width;j++)v+=frac_value(x[j]^(j==width-1?U(1)<<63:0),b[j]);
                U rem=U(v)&(one-1);
                U dx=rem<half?half-rem:rem-half;
                bad|=dx<=2*(width+1);
                scratch[i*N+k]=(v+half)>>58;
            }
        }
        std::unique_ptr<U[]> buffer(new U[2*(N+1)]);
        U*a=buffer.get(),*b=a+N+1;
        a[N]=b[N]=0;
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<count*groups;t++){
            int j=t/groups,i=t%groups,h=i/2;
            bool direct=i%2==0,split=!direct&&paired&&h<2;
            const U*p=plan+j*(3*cols+1);
            apply<width>(direct,split,f[j],p,src+i*N*width,scratch.get()+i*N,a,b);
            U*dst=raw+j*d*2*N;
            if(direct)basis.forward(a,out+(j*ni+h)*N,ps[j]);
            else if(split){
                basis.forward(a,dst+(2*shift+h)*N,ps[j]);
                basis.forward(b,dst+(2*shift+2+h)*N,ps[j]);
            }else if(stage==0||paired){
                dst+=stage==2?4*N:0;
                basis.forward(a,dst,ps[j]);std::fill_n(dst+N,N,U(0));
            }else basis.forward(a,dst+h*N,ps[j]);
        }
    }
    return bad?8:0;
}
extern "C" int entry_words(int width,int stage,int ni,int count,int threads,const U*ps,
          const Frac*frac,const U*plan,const U*src,U*out,U*raw){
#define ENTRY(X) case X:return entry<X>(stage,ni,count,threads,ps,frac,plan,src,out,raw)
    switch(width){ENTRY(1);ENTRY(2);ENTRY(3);ENTRY(4);ENTRY(5);ENTRY(16);ENTRY(17);default:return 3;}
#undef ENTRY
}
}

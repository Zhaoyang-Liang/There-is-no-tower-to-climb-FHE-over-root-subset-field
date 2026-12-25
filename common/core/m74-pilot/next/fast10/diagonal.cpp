// Fixed public diagonal products. The integer reference uses the same primes.
#include <memory>
#include "lowbatch.cpp"
#include "quotient.cpp"
namespace low {
struct Monomial {
    qt::Basis::Triple by_id[N];
    Monomial(){for(auto &v:qt::matrix().planes)for(auto&r:v)by_id[r.id]=r;}
    void change(const U*x,U*y,U p)const{
        for(auto&r:by_id){
            U v=x[r.id]+x[r.u]+x[r.v]+3*p-x[r.w]-x[r.x]-x[r.y];
            if(v>=3*p)v-=3*p;
            if(v>=2*p)v-=2*p;
            y[r.id]=v>=p?v-p:v;
        }
    }
};
const Monomial& mono(){static const Monomial h;return h;}
struct Convert{
    U p,n,factor[21],recip;int shift;
    Convert(U p,int width):p(p){
        Mont f(p);n=f.n;
        U v=f.r;for(int i=0;i<width;i++){factor[i]=v;v=W(v)*f.r%p;}
        factor[width]=p-v;
        shift=63-__builtin_clzll(p);
        recip=(W(1)<<(64+shift))/p;
    }
    inline U final(W a)const{
        // At most eight full words per sum. All primes are below 2^60.
        U t=U(a)*n;
        U v=U((a+W(t)*p)>>64);
        U q=U((W(v)*recip)>>(64+shift));
        U r=v-q*p;
        return r>=p?r-p:r;
    }
    template<int width> inline U residue(const U*x)const{
        W a=(x[width-1]>>63)*factor[width];W b=0,c=0;
        #pragma GCC unroll 16
        for(int i=0;i<width;i++){
            if(i<8)a+=W(factor[i])*x[i];
            else if(i<16)b+=W(factor[i])*x[i];
            else c+=W(factor[i])*x[i];
        }
        U u=final(a);
        if constexpr(width<=8)return u;
        U z=u+final(b);
        if constexpr(width>16)z+=final(c);
        if(z>=p)z-=p;
        return z>=p?z-p:z;
    }
    template<int width> void block(const U*x,U*y)const{
        for(int j=0;j<N;j++)y[j]=residue<width>(x+j*width);
        y[N]=0;
    }
    void apply(const U*x,U*y,int width)const{
        if(width==20)block<20>(x,y);
        if(width==16)block<16>(x,y);
        if(width==9)block<9>(x,y);
        if(width==8)block<8>(x,y);
        if(width==4)block<4>(x,y);
        if(width==3)block<3>(x,y);
        if(width==2)block<2>(x,y);
    }
};
extern "C" int diag_compile(int nt,int lanes,int threads,const U*ps,const U*ws,const U*src,U*out){
    if(nt<1||nt>24||lanes<1||lanes>2||threads<1||threads>48)return 1;
    (void)mono();
    Batch b(nt,ps,ws);
    #pragma omp parallel for num_threads(threads) schedule(dynamic,1)
    for(int t=0;t<nt*lanes;t++){
        int h=t/lanes;
        Buffer tmp(C);
        b.f[h].forward<false>(src+size_t(t)*N,tmp.data());
        auto&m=b.m[h];
        for(int j=0;j<F;j++)out[size_t(t)*F+j]=m.lift(words(tmp)[j]);
    }
    return 0;
}
extern "C" int diag_run(int nt,int lanes,int width,int mix,int threads,const U*ps,
            const U*ws,const U*src,const U*key,U*scratch,U*out){
    if(nt<1||nt>24||lanes<1||lanes>2||threads<1||threads>48||size_t(scratch)%64||
          (width!=20&&width!=16&&width!=9&&width!=8&&width!=4&&width!=3&&width!=2)||(mix&&lanes!=2))return 1;
    Batch b(nt,ps,ws);int rows=nt*2*lanes;
    const auto&V=mono();
    #pragma omp parallel num_threads(threads)
    {
        std::unique_ptr<U[]> v(new U[2*N+1]);
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<rows;t++){
            int h=t/(2*lanes),i=t%(2*lanes);
            Convert plan(ps[h],width);
            U*x=v.get(),*y=x+N+1;
            plan.apply(src+i*N*width,x,width);V.change(x,y,ps[h]);
            Row*z=ptr(scratch,t);
            b.f[h].forward<true>(y,z);
            auto&m=b.m[h];U*w=(U*)z;
            const U*k=key+size_t(t/2)*F;
            for(int j=0;j<F;j++)w[j]=m.red(W(w[j])*k[j]);
            b.r[h].inverse(z,out+t*N);
        }
        if(mix){
            #pragma omp for schedule(static)
            for(int t=0;t<nt*2*N;t++){
                int h=t/(2*N),i=t%(2*N);
                U*a=out+(4*h*N+i),*b=a+2*N;
                U v=*a,w=*b,p=ps[h];*a=add(w,v,p);*b=sub(w,v,p);
            }
        }
    }
    return 0;
}
}

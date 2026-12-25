// Guarded nearest-integer projection to a signed residue directly from
// alternating RNS rows. Only the final modulus is expanded to words.
#include "quotient.cpp"
namespace qt {
struct Driver {U mont,lo,hi;};
using S=__int128_t;
struct Temp {U a;W b;};
struct Remain {I a,b;};
template<int width>
inline void expand(int count,int stride,int index,const U*src,const Field*fields,const Driver*f,
                   const U*qwords,U*out,Temp &tmp){
    // The quotient weights are floor(B/p_j). Their sum can be
    // accumulated independently in every radix-2^64 column.
    W bins[width]={}; U x=0;W y=0;
    for(int j=0;j<count;j++){
        U z=fields[j].red(W(src[j*stride+index])*f[j].mont);
        x+=fields[j].frac(z);
        y+=(W(z)*f[j].hi+U((W(z)*f[j].lo)>>64))>>6;
        const U*t=qwords+j*width;
        #pragma GCC unroll 18
        for(int h=0;h<width;h++)bins[h]+=W(z)*t[h];
    }
    W c=0;
    for(int h=0;h<width;h++){c+=bins[h];out[h]=U(c);c>>=64;}
    tmp={x,y};
}
template<int width>
int project(int count,int blocks,int threads,const U*p,const Driver*f,const U*qwords,
            const U*B,const U*src,U margin,U edge,U*out){
    if(count<=0||count>48||blocks<1||blocks>4||threads<1||threads>48||
       margin>=U(half)||edge>=U(half)||!(B[0]&1))return 1;
    Field fields[48];
    for(int j=0;j<count;j++){
        if(p[j]<(U(1)<<47)||p[j]>=(U(1)<<48)||!(p[j]&1))return 2;
        fields[j].init(p[j]);
    }
    const Basis& base=matrix();
    const int n=blocks*N,ranges=(n+255)/256;
    auto z=new Remain[blocks*(N+1)];
    auto w=new Temp[n];
    for(int l=0;l<blocks;l++)z[l*(N+1)+N]={0,0};
    U zero[width]={};
    unsigned ambiguous=0;
    #pragma omp parallel num_threads(threads) reduction(|:ambiguous)
    {
        #pragma omp for schedule(static)
        for(int a=0;a<ranges;a++){
            int last=std::min(n,(a+1)*256);
            for(int k=a*256;k<last;k++)
                expand<width>(count,n,k,src,fields,f,qwords,out+k*width,w[k]);
        }
        #pragma omp for schedule(static,1)
        for(int a=0;a<blocks*214;a++){
            int l=a/214;
            Remain*t=z+l*(N+1);
            U*y=out+l*N*width;
            for(const auto&r:base.planes[a%214]){
                auto item=w[l*N+r.id];
                auto fix=[&](I x,I Remain::*member,U bound){
                    I g=x-t[r.u].*member-t[r.v].*member+t[r.w].*member+t[r.x].*member+t[r.y].*member;
                    I carry=(g+half)>>58,rem=g-one*carry;
                    t[r.id].*member=rem;
                    ambiguous|=(U(half-(rem<0?-rem:rem))<=bound);
                    return carry;
                };
                I k=I(item.a>>58)+fix(I(item.a&(one-1)),&Remain::a,edge);
                I h=I(item.b>>58)+fix(I(item.b&(one-1)),&Remain::b,margin);
                auto get=[&](int a)->const U*{return a==N?zero:y+width*a;};
                const U*u=get(r.u),*v=get(r.v),*x=get(r.w),*b=get(r.x),*c=get(r.y);
                U*dst=y+width*r.id;S a0=h;
                for(int j=0;j<width;j++){
                    a0+=S(dst[j])-S(B[j])*k-u[j]-v[j]+x[j]+b[j]+c[j];
                    dst[j]=U(a0);
                    a0>>=64;
                }
            }
        }
    }
    delete[]w;delete[]z;
    return ambiguous?8:0;
}
extern "C" int lift_words(int width,int count,int blocks,int threads,const U*p,const Driver*f,
               const U*qwords,const U*B,const U*src,U margin,U edge,U*out){
#define LIFT(X) case X:return project<X>(count,blocks,threads,p,f,qwords,B,src,margin,edge,out)
    switch(width){
        LIFT(1);LIFT(2);LIFT(3);LIFT(4);LIFT(5);LIFT(6);LIFT(7);LIFT(8);
        LIFT(9);LIFT(10);LIFT(11);LIFT(12);LIFT(13);LIFT(14);LIFT(15);LIFT(16);
        LIFT(17);LIFT(18);default:return 3;
    }
#undef LIFT
}
}

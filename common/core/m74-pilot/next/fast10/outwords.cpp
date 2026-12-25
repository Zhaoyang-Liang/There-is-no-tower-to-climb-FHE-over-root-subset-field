// Map a bounded Schur convolution to any odd modulus M, then round
// from M to B without ever reconstructing at the full auxiliary T.
#include "quotient.cpp"
namespace qt {
using S=__int128_t;
struct Frac {U lo,hi;I sign;};
struct Params {U mont;Frac a,b;};
struct Residues {I a,b;};
struct Temp {S a,b;};
inline S fixed(I x,const Frac &v){
    U z=x<0?U(-x):U(x);
    S w=(W(z)*v.hi+U((W(z)*v.lo)>>64))>>6;
    return x<0?-w*v.sign:w*v.sign;
}
template<int width>
int exact(int count,int blocks,int threads,const U*p,const Params*d,const I*plan,
          const U*B,const U*src,U margin,U*out){
    if(count<1||count>24||blocks<1||blocks>4||threads<1||threads>48||
       margin>=U(half)||!(B[0]&1))return 1;
    Field f[24];
    for(int j=0;j<count;j++){
        if(p[j]<(U(1)<<40)||p[j]>=(U(1)<<60)||!(p[j]&1))return 2;
        f[j].init(p[j]);
    }
    const int n=blocks*N;
    const Basis&base=matrix();
    auto h=new Temp[n];
    auto rem=new Residues[blocks*(N+1)];
    for(int i=0;i<blocks;i++)rem[i*(N+1)+N]={};
    U zero[width]={};
    unsigned retry=0;
    #pragma omp parallel num_threads(threads) reduction(|:retry)
    {
        #pragma omp for schedule(static)
        for(int k=0;k<n;k++){
            S sums[width]={};
            S u=0,v=0;I a=0;
            auto use=[&](int j,I z){
                const I*q=plan+j*width;
                u+=fixed(z,d[j].a);
                v+=fixed(z,d[j].b);
                #pragma GCC unroll 16
                for(int i=0;i<width;i++)sums[i]+=S(z)*q[i];
            };
            for(int j=0;j<count;j++){
                U y=f[j].red(W(src[j*n+k])*d[j].mont);
                I z=y>p[j]/2?I(y)-I(p[j]):I(y);
                a+=(z<0?-I(f[j].frac(-z)):I(f[j].frac(z)));
                use(j,z);
            }
            I m0=(a+half)>>58;
            I r=a-one*m0;
            retry|=half-(r<0?-r:r)<=2*count;
            use(count,-m0);
            h[k]={u,v};
            S carry=0;
            for(int i=0;i<width;i++){
                carry+=sums[i];
                out[k*width+i]=U(carry);
                carry>>=64;
            }
        }
        #pragma omp for schedule(static,1)
        for(int t=0;t<blocks*214;t++){
            int l=t/214;U*y=out+l*N*width;Residues*z=rem+l*(N+1);
            for(auto&r:base.planes[t%214]){
                Temp q=h[l*N+r.id];
                auto fix=[&](S v,I Residues::*member){
                    I x=I(U(v)&(one-1))-z[r.u].*member-z[r.v].*member+z[r.w].*member+z[r.x].*member+z[r.y].*member;
                    I k=(x+half)>>58,a=x-k*one;
                    z[r.id].*member=a;
                    retry|=U(half-(a<0?-a:a))<=margin;
                    return I(v>>58)+k;
                };
                I a=fix(q.a,&Residues::a),b=fix(q.b,&Residues::b);
                auto ptr=[&](int i)->const U*{return i==N?zero:y+width*i;};
                auto i0=ptr(r.u),i1=ptr(r.v),i2=ptr(r.w),i3=ptr(r.x),i4=ptr(r.y);
                U*dst=y+r.id*width;S carry=b;
                for(int j=0;j<width;j++){
                    carry+=S(dst[j])-S(a)*B[j]-i0[j]-i1[j]+i2[j]+i3[j]+i4[j];
                    dst[j]=U(carry);carry>>=64;
                }
            }
        }
    }
    delete[] h;delete[] rem;
    return retry?8:0;
}
extern "C" int raw_words(int width,int count,int blocks,int threads,const U*ps,const Params*f,
            const I*plan,const U*B,const U*src,U margin,U*out){
#define RW(X) case X:return exact<X>(count,blocks,threads,ps,f,plan,B,src,margin,out)
    switch(width){RW(1);RW(2);RW(3);RW(4);RW(5);RW(7);RW(9);RW(14);RW(16);RW(19);default:return 3;}
#undef RW
}
}

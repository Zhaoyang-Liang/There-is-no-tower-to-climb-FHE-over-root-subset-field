// Standalone coefficient interface to the coprime tensor transform.
// Aligned buffers are private. Public buffers have scalar alignment only.
#define flow_raw old_flow_raw
#define flow_delta old_flow_delta
#define flow_key old_flow_key
#define flow_switch old_flow_switch
#define raw74 old_raw74
#include "fast60.cpp"
#undef flow_raw
#undef flow_delta
#undef flow_key
#undef flow_switch
#undef raw74
#include "wide35.hpp"
#include <cstring>
namespace one35 {
struct Mont {
    U p,r,n,r2;
    Mont(U p):p(p),r((W(1)<<64)%p),n(1),r2(W(r)*r%p){
        for(int i=0;i<6;i++)n*=2-p*n;
        n=U(0)-n;
        assert(n*p==~U(0));
    }
    inline U red(W a)const{
        U b=U(a)*n;
        U z=U((a+W(b)*p)>>64);
        return z>=p?z-p:z;
    }
    inline U lift(U a)const{return red(W(a)*r2);}
    inline U normal(W a)const{return lift(red(a));}
    inline U scale(W a,U multiplier)const{return red(W(red(a))*multiplier);}
};
using Buffer=std::vector<Row>;
inline U* words(Buffer &r){return reinterpret_cast<U*>(r.data());}
extern "C" int flow_delta(U p,U w,U*inv){
    if(!m74::ok(p,w))return 1;
    Bot f(p,w);Mont m(p);
    Buffer d(C);Vec one(N);one[0]=1;
    f.forward<true>(one.data(),d.data());
    U*b=words(d);U v=1;int zeros=0;
    for(int j=0;j<F;j++){
        inv[j]=v;
        if(b[j])v=W(v)*b[j]%p;
        else zeros++;
    }
    constexpr int duplicates=8*(L*(L-1)*(L-2)/6)+4*L*(L-1);
    if(zeros!=F-duplicates||!v)return 2;
    v=power(v,p-2,p);v=W(v)*m.r2%p;
    for(int j=F;j-->0;){
        if(b[j]){inv[j]=W(inv[j])*v%p;v=W(v)*b[j]%p;}
        else inv[j]=0;
    }
    return v!=m.r2;
}
extern "C" int flow_key(U p,U w,const U*src,U*out){
    if(!m74::ok(p,w))return 1;
    Bot f(p,w);Mont m(p);
    Buffer d(C);
    for(int j=0;j<2;j++){
        f.forward<false>(src+N*j,d.data());
        U*b=words(d);
        for(int t=0;t<F;t++)out[t+F*j]=m.lift(b[t]);
    }
    return 0;
}
extern "C" int flow_raw(U p,U w,const U*rv,int count,int square,const U*inv,U*hold,U*quadratic){
    if(!m74::ok(p,w)||count<1||count>8)return 1;
    Bot f(p,w),r(p,power(w,p-2,p));Mont m(p);
    Buffer a(C),b(C),c(square?0:C),d(square?0:C);
    U*A=words(a),*B=words(b),*X=square?A:words(c),*Y=square?B:words(d);
    if(count==1){
        f.forward<true>(rv,a.data());f.forward<true>(rv+N,b.data());
        if(!square){f.forward<true>(rv+2*N,c.data());f.forward<true>(rv+3*N,d.data());}
        for(int j=0;j<F;j++){
            U x=A[j],y=B[j],z=X[j],s=Y[j];
            hold[j]=m.scale(W(x)*z,inv[j]);
            hold[F+j]=m.scale(W(y)*z+W(x)*s,inv[j]);
            A[j]=m.scale(W(y)*s,inv[j]);
        }
    }else{
        std::vector<W> sum(3*F);
        for(int t=0;t<count;t++){
            const U*src=rv+t*(square?2:4)*N;
            f.forward<true>(src,a.data());f.forward<true>(src+N,b.data());
            if(!square){f.forward<true>(src+2*N,c.data());f.forward<true>(src+3*N,d.data());}
            for(int j=0;j<F;j++){
                sum[j]+=W(A[j])*X[j];
                sum[F+j]+=W(B[j])*X[j]+W(A[j])*Y[j];
                sum[2*F+j]+=W(B[j])*Y[j];
            }
        }
        for(int j=0;j<F;j++){
            hold[j]=m.scale(sum[j],inv[j]);
            hold[F+j]=m.scale(sum[F+j],inv[j]);
            A[j]=m.scale(sum[2*F+j],inv[j]);
        }
    }
    r.inverse(a.data(),quadratic);
    return 0;
}
extern "C" int flow_switch(U p,U w,const U*digits,const U*key,int d,const U*hold,U mult,U*dst){
    if(!m74::ok(p,w)||d>2||d<1||mult>=p)return 1;
    Bot f(p,w),r(p,power(w,p-2,p));Mont m(p);
    Buffer a(C),b(d==1?0:C),v(C);
    f.forward<true>(digits,a.data());
    if(d==2)f.forward<true>(digits+N,b.data());
    U*A=words(a),*B=words(b),*V=words(v),mu=m.lift(mult);
    for(int c=0;c<2;c++){
        for(int j=0;j<F;j++){
            int k=c*F+j;
            W s=W(A[j])*key[k];
            if(d==2)s+=W(B[j])*key[2*F+k];
            if(mult)s+=W(mu)*hold[k];
            V[j]=m.red(s);
        }
        r.inverse(v.data(),dst+c*N);
    }
    return 0;
}
extern "C" int raw74(U p,U w,const U*x,const U*y,int count,int plain,U*out){
    if(!m74::ok(p,w)||count!=1)return 1;
    Bot f(p,w),r(p,power(w,p-2,p));Mont m(p);
    Buffer a(C),b(C),c(C),d(plain?0:C);
    f.forward<true>(x,a.data());f.forward<true>(x+N,b.data());
    f.forward<false>(y,c.data());if(!plain)f.forward<false>(y+N,d.data());
    U*A=words(a),*B=words(b),*X=words(c),*Y=words(d);
    for(int j=0;j<F;j++){
        U u=A[j],v=B[j],s=X[j],t=plain?0:Y[j];
        A[j]=m.normal(W(u)*s);
        B[j]=m.normal(W(v)*s+W(u)*t);
        if(!plain)X[j]=m.normal(W(v)*t);
    }
    r.inverse(a.data(),out);r.inverse(b.data(),out+N);
    if(plain)std::fill_n(out+2*N,N,U(0));else r.inverse(c.data(),out+2*N);
    return 0;
}
extern "C" int spectrum_size(){return F;}
}

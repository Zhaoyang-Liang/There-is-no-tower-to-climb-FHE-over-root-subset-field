// Coefficient-domain additive-compound moments, with the original F_ab keys.
// One reverse-and-correlate transform per retained exponent pair. All public
// multipliers and all ciphertext arithmetic here are exact modulo a CRT prime.
#include "mixed.cpp"
#include <array>
#include <vector>
#include <algorithm>
#include <cstring>
using I=__int128_t;
using Vec=std::vector<U>;
namespace coef {
inline U residue(int64_t x,U p){I r=I(x)%I(p);return r<0?U(r+p):U(r);}
inline U mont(W x,U p,U inv){
    U r=(x+W(U(x)*inv)*p)>>64;
    if(r>=2*p)r-=2*p;
    return r>=p?r-p:r;
}
inline int pair(int m,int i,int j){return i*(2*m-i-1)/2+j-i-1;}
struct FFT {
    U p,inv,fac; int n; Plan f,b;
    FFT(int m,U q,U root):p(q),n(2*m),f(n,root,p),b(n,power(root,p-2,p),p){
        inv=1;for(int j=0;j<6;j++)inv*=2-p*inv;inv=0-inv;
        fac=W((W(1)<<64)%p)*power(n,p-2,p)%p;
    }
    void forward(U*x) const{U buf[256];f.run(x,buf);std::copy_n(buf,n,x);}
    void inverse(U*x) const{U buf[256];b.run(x,buf);std::copy_n(buf,n,x);}
};
// Per input store two m-by-m direct matrices followed by m correlations.
inline void prepare(int m,U p,int ni,const FFT& plan,const int64_t* data,U* table){
    const int n=m*2;
    Mult adj(plan.fac,p);
    for(int j=0;j<ni;j++){
        const int64_t *off=data+j*2*m*m,*diag=off+m*m;
        U* z=table+j*4*m*m;
        for(int i=0;i<m;i++){
            U* line=z+2*m*m+i*n;
            for(int k=0;k<m;k++){
                U a=residue(off[i*m+k],p),b=residue(diag[i*m+k],p);
                z[i*m+k]=add(a,b,p);z[m*m+i*m+k]=b;line[k]=a;
            }
            // t^(m+r)=t^(1+r)-2*t^r. Only r <= m-5 enters valid outputs.
            for(int k=0;k<m-1;k++)line[m+k]=sub(line[k+1],add(line[k],line[k],p),p);
            line[n-1]=0;
            plan.forward(line);
            for(int h=0;h<n;h++)line[h]=adj(line[h]);
        }
    }
}
}
extern "C" int compound_prepare(int m,U p,U root,int ni,const int64_t* mat,U* table){
    if(m!=74||ni<1||ni>4||p>=(U(1)<<60)||power(root,m,p)!=p-1||power(root,4,p)==1)return 1;
    coef::FFT plan(m,p,root);coef::prepare(m,p,ni,plan,mat,table);return 0;
}
extern "C" int compound_lines(int m,U p,U root,int ni,const U* table,const U* src,U* lines,int begin,int end){
    if(begin<0||begin>=end||end>m*(m-1)/2||ni<1||ni>4||p>=(U(1)<<60))return 1;
    const int n=2*m,L=m-3;Index A(m);int N=A.total;
    coef::FFT plan(m,p,root);
    alignas(64) U c[4][148],x[4][148],z[148];
    for(int u=0;u<m;u++)for(int v=u+1;v<m;v++){
        int id=coef::pair(m,u,v);if(id<begin||id>=end)continue;
        for(int j=0;j<ni;j++){
            std::fill_n(x[j],n,0);
            for(int l=0;l<m;l++){
                U a=0,b=0;
                if(l!=u&&l!=v){
                    int sign,pos=A.sorted(l,u,v,sign);
                    a=src[(2*j)*N+pos];b=src[(2*j+1)*N+pos];
                    if(sign<0){a=neg(a,p);b=neg(b,p);}
                }
                c[j][l]=a;c[j][l+m]=b;x[j][l?n-l:0]=b;
            }
            plan.forward(x[j]);
        }
        for(int i=0;i<m;i++){
            U *dst=lines+size_t(id*m+i)*(L+2);
            W t0=0,t1=0;
            for(int j=0;j<ni;j++){
                const U *q=table+j*4*m*m+i*m;
                for(int l=0;l<m;l++){
                    t0+=W(q[l])*c[j][l];t1+=W(q[l+m*m])*c[j][l+m];
                }
                t0%=p;t1%=p;
            }
            // Max 74 products per input of two numbers strictly smaller than 2^60.
            dst[0]=t0%p;dst[1]=t1%p;
            const U *base=table+2*m*m+i*n;
            for(int f=0;f<n;f++){
                W acc=0;
                for(int j=0;j<ni;j++)acc+=W(x[j][f])*base[j*4*m*m+f];
                z[f]=coef::mont(acc,p,plan.inv);
            }
            plan.inverse(z);
            std::copy_n(z,L,dst+2);
        }
    }
    return 0;
}
namespace coef {
inline U powered(const U* a,int i,int b,int m,int e,U p){
    // First two powers of the coefficient companion X. Output index 1 has
    // both the ordinary shift and the wrapped high coefficient.
    const int d=m-1;
    if(e==0)return a[i*d+b];
    if(e==1){
        U hi=a[(m-1)*d+b];
        if(i==0)return neg(add(hi,hi,p),p);
        if(i==1)return add(a[b],hi,p);
        return a[(i-1)*d+b];
    }
    if(i==0){U v=a[(m-2)*d+b];return neg(add(v,v,p),p);}
    if(i==1){U v=a[(m-1)*d+b];return sub(a[(m-2)*d+b],add(v,v,p),p);}
    if(i==2)return add(a[b],a[(m-1)*d+b],p);
    return a[(i-2)*d+b];
}
}
extern "C" int compound_join(int m,U p,const U* lines,U* moments,int begin,int end){
    Index A(m);const int N=A.total,d=m-1,L=m-3;
    if(begin<0||begin>=end||end>N)return 1;
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
        int pos=A(i,j,k);if(pos<begin||pos>=end)continue;
        const U* a=lines+coef::pair(m,j,k)*m*d;
        const U* b=lines+coef::pair(m,i,k)*m*d;
        const U* c=lines+coef::pair(m,i,j)*m*d;
        auto one=[&](int l,int e){
            return add(sub(coef::powered(a,i,l,m,e,p),coef::powered(b,j,l,m,e,p),p),coef::powered(c,k,l,m,e,p),p);
        };
        moments[pos]=one(0,0);moments[(3*L+1)*N+pos]=one(1,0);
        for(int r=0;r<L;r++){
            for(int e=0;e<3;e++)moments[(1+3*r+e)*N+pos]=one(r+2,e);
        }
    }
    return 0;
}

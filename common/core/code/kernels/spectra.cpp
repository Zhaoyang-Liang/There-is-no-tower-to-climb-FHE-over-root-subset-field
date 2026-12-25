// Public exact arithmetic only. All operands use alternating spectra, including
// both sides of a ciphertext square. Pointwise division by one Vandermonde
// uses only noncolliding NTT coordinates in an auxiliary prime. No division in Q.
#include "planned_subset64.cpp"
#include "cubes.hpp"
#include "symblocks.hpp"
#include "inverse.hpp"
#include <array>
#include <memory>
#include <mutex>
namespace spectra {
struct Monomial {
    std::vector<std::array<int,5>> source;
    explicit Monomial(int m){
        Index I(m);
        auto pos=[&](int a,int b,int c){
            if(a<0||b<0||c<0||a>m-3||b>m-3||c>m-3)return -1;
            return sym(I,a,b,c);
        };
        source.reserve(I.total);
        for(int a=0;a<=m-3;a++)for(int b=a;b<=m-3;b++)for(int c=b;c<=m-3;c++){
            source.push_back({pos(a-1,b-1,c+2),pos(a-2,b+1,c+1),
                       pos(a,b-1,c+1),pos(a-1,b+1,c),pos(a-2,b,c+2)});
        }
    }
    void forward(const U *src,U p,U *out)const{
        for(int i=0;i<int(source.size());i++){
            const auto& k=source[i];
            U x=src[i]+3*p;
            for(int j=0;j<2;j++)if(k[j]>=0)x+=src[k[j]];
            for(int j=2;j<5;j++)if(k[j]>=0)x-=src[k[j]];
            out[i]=symlayer::canonical(x,p);
        }
    }
};
const Monomial& plan(int m){
    static std::once_flag once[65];
    static std::unique_ptr<Monomial> index[65];
    std::call_once(once[m],[m](){index[m].reset(new Monomial(m));});
    return *index[m];
}
inline bool ok(int m,U p){return 8<=m&&m<=64&&!(m&(m-1))&&p>5&&p<(U(1)<<60);}
struct Red {
    U p,neg_inv;
    explicit Red(U p):p(p){
        U inv=1;for(int j=0;j<6;j++)inv*=2-p*inv;neg_inv=0-inv;
    }
    // Accept a sum of <=16 products of canonical residues. No intermediate wrap.
    U operator()(W x)const{
        U v=(x+W(U(x)*neg_inv)*p)>>64;
        return v>=p?v-p:v;
    }
};
static int factors(int m,U p,U omega,U* out){
    if(!ok(m,p)||power(omega,m,p)!=p-1)return 1;
    const int n=2*m;
    auto& tb=plan(m);
    auto& b=wedge::plan(n);
    const auto& z=exterior_inverse::get(n);
    if(tb.source.size()!=size_t(choose3(m))||b.stages.empty()||z.offsets.empty())return 2;
    U root[128]={1},inv[128]={0};
    for(int i=1;i<n;i++){
        root[i]=W(root[i-1])*omega%p;
        inv[i]=power(sub(root[i],1,p),p-2,p);
    }
    auto diff=[&](int i,int j)->U{return W(root[(n-i)%n])*inv[j-i]%p;};
    U R=(W(1)<<64)%p;U norm=W(R)*R%p;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        U a=W(norm)*diff(i,j)%p;
        for(int k=j+1;k<n;k++){
            U c=W(diff(i,k))*diff(j,k)%p;
            *out++=W(a)*c%p;
        }
    }
    return 0;
}
static int forward(int m,U p,U omega,const U* in,int mono,U* out){
    if(!ok(m,p))return 1;
    int n=m*2;const Index A(n);
    std::vector<U> coeff;
    if(mono){
        coeff.resize(choose3(m));plan(m).forward(in,p,coeff.data());in=coeff.data();
    }
    std::vector<U> a(A.total);
    if(!wedge::transform(a,in,A,p,omega,2))std::fill(a.begin(),a.end(),0);
    std::copy_n(a.data(),a.size(),out);
    return 0;
}
static int product(int m,U p,U root,const U* v,int terms,int mode,int component,const U* norm,U *out,bool hold=false,const int* layout=nullptr,bool minus=false){
    if(!ok(m,p)||mode<0||mode>2||terms<=0||terms>8||component<0||component>=(mode==2?6:3))return 3;
    if(mode==2&&terms!=1)return 4;
    Index A(2*m);int F=A.total,step=(mode==1?2:4)*F;
    Red red(p);
    std::vector<U> z(F);
    for(int t=0;t<F;t++){
        W x=0,y=0;
        for(int k=0;k<terms;k++){
            const U* s=layout?v:v+k*step+t;
            auto val=[&](int j)->U{return layout?v[size_t(layout[k*(mode==1?2:4)+j])*F+t]:s[j*F];};
            U a=val(0),b=val(1),c=mode==1?a:val(2),d=mode==1?b:val(3);
            switch(component){
                case 0:x+=W(a)*c;break;
                case 1:x+=W(a)*d+W(b)*c;break;
                case 2:x+=W(b)*d;break;
                case 3:x=W(c)*c;y=W(a)*a;break;
                case 4:x=W(2*c)*d;y=W(2*a)*b;break;
                case 5:x=W(d)*d;y=W(b)*b;break;
            }
        }
        U a=red(x);
        if(component>=3)a=sub(a,red(y),p);
        z[t]=red(W(a)*norm[t]);
        if(minus && z[t])z[t]=p-z[t];
    }
    if(hold){
        if(component>1||mode==2)return 6;
        std::copy_n(z.data(),F,out);
        return 0;
    }
    return exterior_inverse::apply(z,A,p,root,out);
}
static int relin(int m,U p,U root,const U* d,int rows,int component,const U* key,U* out,
                 const U* extra=nullptr,U scale=0,const U* weighted=nullptr){
    if(!ok(m,p)||rows<=0||rows>16||component<0||component>1)return 5;
    Index A(2*m);int F=A.total;
    Red red(p);
    std::vector<U> z(F);
    for(int t=0;t<F;t++){
        W x=0;
        for(int k=0;k<rows;k++)x+=W(d[k*F+t])*key[(2*k+component)*F+t];
        if(weighted){
            if(!extra || rows>15 || scale>1)return 8;
            x+=W(scale?p-extra[t]:extra[t])*weighted[t];
        }
        z[t]=red(x);
    }
    if(extra && !weighted){
        if(scale>=p)return 7;
        Mult f(scale,p);
        for(int t=0;t<F;t++)z[t]=add(z[t],f(extra[t]),p);
    }
    return exterior_inverse::apply(z,A,p,root,out);
}
}
extern "C" int rs_factors(int m,U p,U omega,U* out){
    try{return spectra::factors(m,p,omega,out);}catch(...){return 10;}
}
extern "C" int rs_spectrum(int m,U p,U omega,const U* src,int mono,U* out){
    try{return spectra::forward(m,p,omega,src,mono,out);}catch(...){return 10;}
}
extern "C" int rs_product(int m,U p,U omega,const U* src,int terms,int mode,int component,const U* norm,U* out){
    try{return spectra::product(m,p,omega,src,terms,mode,component,norm,out);}catch(...){return 10;}
}
extern "C" int rs_relinearize(int m,U p,U omega,const U* src,int rows,int component,const U* pub,U* out){
    try{return spectra::relin(m,p,omega,src,rows,component,pub,out);}catch(...){return 10;}
}

// Leave the direct product in alternating spectrum coordinates. Both
// direct and switching terms have the same folding map after the inverse.
extern "C" int rs_product_hold(int m,U p,U omega,const U* src,int terms,int mode,int component,const U* norm,U* out){
    try{return spectra::product(m,p,omega,src,terms,mode,component,norm,out,true);}catch(...){return 10;}
}
extern "C" int rs_relinearize_join(int m,U p,U omega,const U* src,int rows,int component,const U* pub,U* out,const U* extra,U scale){
    try{return spectra::relin(m,p,omega,src,rows,component,pub,out,extra,scale);}catch(...){return 10;}
}

// An input may occur in several products or multiple times in one dot
// product. The compact row layout points to the common forward spectra.
extern "C" int rs_product_indexed(int m,U p,U root,const U* src,int count,
              const int* index,int terms,int mode,int component,int minus,
              const U* norm,U* out) {
    if(mode<0 || mode>1 || terms<=0 || terms>8 || component<0 || component>2 ||
       !src || !index || !norm || !out || count<2 || count>128 || minus<0 || minus>1)return 8;
    for(int j=0;j<terms*(mode==1?2:4);j++)if(index[j]<0||index[j]>=count)return 9;
    try{return spectra::product(m,p,root,src,terms,mode,component,norm,out,component<2,index,minus!=0);}
    catch(...){return 10;}
}
#ifdef COSET_ORDER
extern "C" int rs_order(int m,U* values,int rows) {
    try {
        if(!values||m!=64||rows<=0)return 1;
        const auto& perm=bitlane::plan(m).permutation;
        std::vector<U> temp(perm.size());
        for(int j=0;j<rows;j++){
            for(size_t i=0;i<perm.size();i++)temp[i]=values[perm[i]];
            std::copy(temp.begin(),temp.end(),values);values+=perm.size();
        }
        return 0;
    }catch(...){return 10;}
}
#endif

// Leave the two direct components in a common Montgomery numerator.
// The third component alone is normalized and inverted immediately.
extern "C" int rs_direct_pair(int m,U p,const U* src,int count,const int* idx,
                    int terms,int mode,int minus,U* hold) {
    if(!spectra::ok(m,p)||m!=64||!src||!hold||terms<1||terms>8||mode<0||mode>1||
        count<2||count>128||minus<0||minus>1)return 3;
    const int F=choose3(2*m),span=mode?2:4;
    const U *a[8],*b[8],*c[8],*d[8];
    for(int j=0;j<terms*span;j++){
        int i=idx?idx[j]:j;
        if(i<0||i>=count)return 4;
        int k=j/span;
        auto v=src+F*i;
        switch(j%span){
            case 0:a[k]=v;break;
            case 1:b[k]=v;break;
            case 2:c[k]=v;break;
            case 3:d[k]=v;break;
        }
    }
    spectra::Red red(p);
    auto sign=[&](U a){return minus&&a?p-a:a;};
    if(mode){
        for(int i=0;i<F;i++){
            W x=0,y=0;
            for(int j=0;j<terms;j++){
                U u=a[j][i];x+=W(u)*u;y+=W(u)*b[j][i];
            }
            hold[i]=sign(red(x));hold[i+F]=sign(red(y+y));
        }
    }else{
        for(int i=0;i<F;i++){
            W x=0,y=0;
            for(int j=0;j<terms;j++){
                U u=a[j][i],v=c[j][i];
                x+=W(u)*v;y+=W(u)*d[j][i]+W(v)*b[j][i];
            }
            hold[i]=sign(red(x));hold[i+F]=sign(red(y));
        }
    }
    return 0;
}
extern "C" int rs_weight_norm(int m,U p,const U* norm,U scale,U* out){
    if(m!=64||p<7||p>=(U(1)<<60)||!norm||!out||scale>=p)return 5;
    const int F=choose3(2*m);Mult f(scale,p);
    for(int j=0;j<F;j++)out[j]=f(norm[j]);
    return 0;
}
extern "C" int rs_coadd(int m,U p,U root,const U* src,int rows,int component,const U* pub,
                          U* out,const U* hold,const U* weighted,int neg){
    if(m!=64||neg<0||neg>1||!hold||!weighted||rows>15)return 3;
    try{return spectra::relin(m,p,root,src,rows,component,pub,out,hold,U(neg),weighted);}
    catch(...){return 10;}
}

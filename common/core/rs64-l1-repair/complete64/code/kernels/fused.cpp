// Compose a public one-variable linear map with evaluation-key components.
// Arithmetic in an auxiliary prime, never in a floating-point embedding.
// The two remaining variables need only a symmetric square and an alternating
// square. NTT lengths are exactly 2*m. All inputs must be canonical residues.
#include "planned_subset64.cpp"
#include "cubes.hpp"
#include "symblocks.hpp"
#include "vec8.hpp"
#include <array>
#include <cstring>
#ifndef FC_STYLE
#define FC_STYLE 0
#endif
namespace fc {
using namespace vec8;
using I=__int128_t;
using Plane=std::vector<Cell>;
inline int tri(int n,int i,int j){return i*(2*n-i-1)/2+j;}
inline int tri2(int n,int i,int j){return i<=j?tri(n,i,j):tri(n,j,i);}
inline int alt2(int n,int i,int j){return i*(2*n-i-1)/2+j-i-1;}
inline int pair_count(int m){return (m-1)*(m-2)/2;}
inline bool ok(int m,U p,U root){
    return m>=8&&m<=64&&!(m&(m-1))&&p<(U(1)<<60)&&power(root,m,p)==p-1;
}
inline U residue(int64_t a,U p){I v=I(a)%p;return v<0?U(v+p):U(v);}
struct Plan{
    int m,n;
    U p;
    R pv;
    std::vector<int> rev;
    std::vector<Tw> w,inv;
    Plan(int m,U p,U root):m(m),n(2*m),p(p),pv(rep(p)),rev(reversal(n)){
        U z=1,t=1,ri=power(root,p-2,p);
        for(int i=0;i<m;i++){
            w.emplace_back(z,p);inv.emplace_back(t,p);
            z=W(z)*root%p;t=W(t)*ri%p;
        }
    }
    // Decimation in time. Both indices are already bit reversed.
    void square(Cell* a,bool reverse)const{
        auto&tw=reverse?inv:w;
        for(int h=1;h<n;h*=2){
            int step=m/h;
            for(int row=0;row<n;row++){
                Cell* r=a+row*n;
                for(int b=0;b<n;b+=2*h)
                    for(int i=0;i<h;i++)fly(r[b+i].v,r[b+i+h].v,tw[i*step],pv);
            }
            for(int b=0;b<n;b+=2*h){
                for(int i=0;i<h;i++){
                    Cell* r=a+(b+i)*n;
                    for(int j=0;j<n;j++)fly(r[j].v,r[h*n+j].v,tw[i*step],pv);
                }
            }
        }
    }
    void scalar(U* a)const{
        for(int h=1;h<n;h*=2){
            int step=m/h;
            for(int b=0;b<n;b+=2*h)for(int j=0;j<h;j++){
                const auto& z=w[j*step];U u=a[b+j],v=a[b+j+h];
                v=v*z.w-U((W(v)*z.t)>>64)*p;if(v>=p)v-=p;
                a[b+j]=add(u,v,p);a[b+j+h]=sub(u,v,p);
            }
        }
    }
    void square_scalar(U* a)const{
        alignas(64) U b[128];
        for(int r=0;r<n;r++)scalar(a+r*n);
        for(int j=0;j<n;j++){
            for(int i=0;i<n;i++)b[i]=a[i*n+j];
            scalar(b);
            for(int i=0;i<n;i++)a[i*n+j]=b[i];
        }
    }
    // kappa is a fourth root in the auxiliary field. This is a purely
    // finite-field change of coordinates, unrelated to CKKS embeddings.
    U kappa()const{return w[m/2].w;}
    std::vector<Tw> matrix(const int64_t* M,int channel)const{
        std::vector<U> a(n*n);
        for(int i=0;i<m;i++){
            U* row=a.data()+rev[i]*n;
            for(int t=0;t<m;t++){
#ifdef FC_SPLIT
                U x=residue(M[i*m+t],p),y=U(W(kappa())*residue(M[m*m+i*m+t],p)%p);
                row[rev[t]]=channel?sub(x,y,p):add(x,y,p);
#else
                row[rev[t]]=residue(M[channel*m*m+i*m+t],p);
#endif
            }
            for(int t=0;t<m-1;t++)row[rev[t+m]]=sub(row[rev[t+1]],add(row[rev[t]],row[rev[t]],p),p);
        }
        square_scalar(a.data());
        Mult norm(power(n*n,p-2,p),p);
        std::vector<Tw> t;t.reserve(n*n);
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)t.emplace_back(norm(a[rev[i]*n+rev[j]]),p);
        return t;
    }
    void inverse(const Cell* src,Cell* dst,const Tw* factor)const{
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)
            dst[i*n+j].v=factor[i*n+j](src[rev[i]*n+rev[j]].v,pv);
        square(dst,true);
    }
    void fold(Cell* a)const{
        // Degree before reduction <= 2m-2 in either variable.
        for(int i=0;i<m;i++)for(int j=0;j<m;j++){
            R x=canonical(a[i*n+j].v,pv),y=canonical(a[(m+i)*n+j].v,pv);
            x=minus(x,plus(y,y,pv),pv);
            if(i)x=plus(x,canonical(a[(m+i-1)*n+j].v,pv),pv);
            a[i*n+j].v=x;
        }
    }
};
inline void transpose8(U*dst,const Cell*orig,int stride){
    alignas(64) U buf[8][8];
    for(int i=0;i<8;i++)_mm512_store_si512(buf[i],orig[i*stride].v);
    for(int k=0;k<8;k++){
        R v=_mm512_setr_epi64(buf[0][k],buf[1][k],buf[2][k],buf[3][k],buf[4][k],buf[5][k],buf[6][k],buf[7][k]);
        _mm512_storeu_si512(dst+k*8,v);
    }
}
struct Public{
    const Plan& f;
    int m,n,L,T,pad;
    Index a;
    std::vector<Tw> val[2];
    std::vector<int> ids;
    Public(const Plan& f,const int64_t* matrices):f(f),m(f.m),n(f.n),L(m-3),
        T(pair_count(m)),pad((T+7)&~7),a(m),ids(m*pad,-1){
        for(int r=0;r<2;r++)val[r]=f.matrix(matrices,r);
        for(int x=0;x<=m-3;x++)for(int u=0;u<=m-3;u++)for(int v=u;v<=m-3;v++)
            ids[x*pad+tri(m-2,u,v)]=sym(a,x,u,v);
    }
    // key[a,b,component,index], out[component,op,i/8,n0,pair,i%8].
    void apply(const U* key,int component,int first,int last,U* out)const{
        const R p=f.pv;
        Plane v(n*n),z(n*n);
        for(int t=first;t<last;t++){
            for(auto& c:v)c.v=rep(0);
            for(int b=0;b<L;b++){
                for(int x=0;x<m;x++){
                    R s=rep(0);
                    for(int h=0;h<3;h++)if(x>=h&&x-h<=m-3){
                        const int* at=ids.data()+(x-h)*pad+t*8;
                        __m256i ix=_mm256_loadu_si256((const __m256i*)at);
                        const U* k=key+((h*L+b)*2+component)*a.total;
                        R y=_mm512_mask_i32gather_epi64(rep(0),t*8+8<=T?255:((1<<(T-t*8))-1),ix,k,8);
                        s+=y;
                    }
                    v[f.rev[x]*n+f.rev[b?n-b:0]].v=s;
                }
            }
            f.square(v.data(),false);
            for(int r=0;r<2;r++){
                f.inverse(v.data(),z.data(),val[r].data());
                f.fold(z.data());
                U* base=out+size_t(component*2+r)*m*m*pad;
                for(int i=0;i<m;i+=8)for(int j=0;j<m;j++){
                    U* d=base+((i/8*m+j)*pad+t*8)*8;
                    transpose8(d,&z[i*n+j],n);
                }
            }
        }
    }
};
}
extern "C" int fc_weights(int m,U p,U root,const int64_t* matrices,const U* key,
                          int component,int first,int last,U* out){
    if(!fc::ok(m,p,root)||component<0||component>=2||first<0||last>(fc::pair_count(m)+7)/8||first>=last)return 2;
    fc::Plan f(m,p,root);fc::Public a(f,matrices);
    a.apply(key,component,first,last,out);return 0;
}

namespace fc {
// Two-variable symmetric spectrum. A repeated index is a 3-dimensional
// block, and every distinct pair of butterflies gives a 4-dimensional block.
#if FC_STYLE == 2 || FC_STYLE == 4 || FC_STYLE == 5
struct FoldTw {
    U a,b,c,d;
    FoldTw(U v,U p){
        U t=(W(v)<<31)%p,mask=(U(1)<<30)-1;
        a=v&mask;b=t&mask;c=v>>30;d=t>>30;
    }
    // Split x in 31-bit limbs and the two fixed residues in 30-bit
    // limbs. No 64-bit lane products or variable division are required.
    inline R operator()(R x,R p,R gap)const{
        R y=_mm512_srli_epi64(x,31);
        R z=x&rep((U(1)<<31)-1);
        R low=half(z,rep(a))+half(y,rep(b));
        R high=half(z,rep(c))+half(y,rep(d));
        R u=(low&rep((U(1)<<60)-1))+_mm512_slli_epi64(high&rep((U(1)<<30)-1),30);
        R t=_mm512_srli_epi64(low,60)+_mm512_srli_epi64(high,30);
        return trim(u+half(t,gap),p+p);
    }
};
inline void foldfly(R&x,R&y,const FoldTw&w,R p,R gap) {
    R u=trim(x,p+p),v=w(y,p,gap);x=u+v;y=u+(p+p)-v;
}
#endif
struct SymSquare {
    struct First {int src,a,b,c,d;};
    struct Quad {int a,b,c,d;};
    struct Same {int a,b,c;};
    const Plan& pl;
    std::vector<First> start;
    std::vector<Same> same;
    std::vector<Quad> quads;
    std::vector<Tw> w,w2;
#if FC_STYLE == 2 || FC_STYLE == 4 || FC_STYLE == 5
    std::vector<FoldTw> folded;
#if FC_STYLE == 5
    std::vector<FoldTw> together;
#endif
#endif
#if FC_STYLE >= 3
    std::vector<int> lookup;
#endif
    int m,n;
    SymSquare(const Plan& f):pl(f),m(f.m),n(f.n){
        auto rev=reversal(m);
        for(int i=0;i<m;i++)for(int j=i;j<m;j++){
            int u=rev[i],v=rev[j],h=u<m-2&&v<m-2?tri2(m-2,u,v):-1;
            start.push_back({h,tri(n,2*i,2*j),tri(n,2*i,2*j+1),tri2(n,2*i+1,2*j),tri(n,2*i+1,2*j+1)});
        }
#if FC_STYLE >= 3
        lookup.resize(n*(n+1)/2);
        for(auto& s:start)lookup[s.a]=lookup[s.b]=lookup[s.c]=lookup[s.d]=s.src;
#endif
#if FC_STYLE == 5
        together.reserve(2*m);
        for(int i=0;i<2*m;i++)together.emplace_back(i<m?f.w[i].w:f.p-f.w[i-m].w,f.p);
#endif
        for(int h=2;h<n;h*=2){
            auto lo=[&](int i){return i+(i/h)*h;};
            for(int i=0;i<m;i++){
                int r=lo(i);
                const auto &v=f.w[(i%h)*(m/h)];
                w.push_back(v);w2.emplace_back(W(v.w)*v.w%f.p,f.p);
#if FC_STYLE == 2 || FC_STYLE == 4 || FC_STYLE == 5
                folded.emplace_back(v.w,f.p);
#endif
                same.push_back({tri(n,r,r),tri(n,r,r+h),tri(n,r+h,r+h)});
                for(int j=i+1;j<m;j++){
                    int q=lo(j);
                    quads.push_back({tri(n,r,q),tri(n,r,q+h),tri2(n,r+h,q),tri(n,r+h,q+h)});
                }
            }
        }
    }
    void act(const U* x,Cell* a)const{
        R p=pl.pv;
        const auto* q=quads.data();
        int begin=0;
#if FC_STYLE >= 3
        auto get=[&](int i){
            int t=lookup[i];
            return t<0?rep(0):_mm512_loadu_si512(x+t*8);
        };
        auto direct=[&](R&v,R&u){R z=v;v=z+u;u=z+(p+p)-u;};
        for(int i=0;i<m;i++){
            auto s=same[i];
            R h=get(s.a),l=get(s.b),r=get(s.c);
            pair3(h,l,r,w[i],w2[i],p);
            a[s.a].v=h;a[s.b].v=l;a[s.c].v=r;
            for(int j=i+1;j<m;j++,q++){
                R x0=get(q->a),x1=get(q->b),x2=get(q->c),x3=get(q->d);
                if(j&1){fly(x0,x1,w[j],p);fly(x2,x3,w[j],p);}
                else{direct(x0,x1);direct(x2,x3);}
                if(i&1){fly(x0,x2,w[i],p);fly(x1,x3,w[i],p);}
                else{
                    x0=trim(x0,p+p);x1=trim(x1,p+p);
                    x2=trim(x2,p+p);x3=trim(x3,p+p);
                    direct(x0,x2);direct(x1,x3);
                }
                a[q->a].v=x0;a[q->b].v=x1;a[q->c].v=x2;a[q->d].v=x3;
            }
        }
        begin=m;
#else
        for(const auto& f:start){
            R y=f.src<0?rep(0):_mm512_loadu_si512(x+f.src*8);
            a[f.a].v=a[f.b].v=a[f.c].v=a[f.d].v=y;
        }
#endif
        for(int k=begin;k<(int)w.size();k+=m)for(int i=0;i<m;i++){
#if FC_STYLE == 5
            int h=2<<(k/m),step=m/h,base=(i%h)*step;
#endif
            auto s=same[k+i];
            pair3(a[s.a].v,a[s.b].v,a[s.c].v,w[k+i],w2[k+i],p);
            for(int j=i+1;j<m;j++,q++){
                R x0=a[q->a].v,x1=a[q->b].v,x2=a[q->c].v,x3=a[q->d].v;
#if FC_STYLE == 2 || FC_STYLE == 4 || FC_STYLE == 5
                R gap=rep((U(1)<<60)-pl.p);
#if FC_STYLE == 5
                // Pull both diagonal factors in front of the 2-D sum and
                // difference. The corner has only one twiddle, alpha*beta.
                R p2=p+p,p4=p2+p2;
                R z00=trim(x0,p2),b=folded[k+j](x1,p,gap);
                R c=folded[k+i](x2,p,gap),d=together[base+(j%h)*step](x3,p,gap);
                R s=z00+b,t=z00+p2-b,u=c+d,v=c+p2-d;
                x0=trim(s+u,p4);x1=trim(t+v,p4);
                x2=trim(s+p4-u,p4);x3=trim(t+p4-v,p4);
#else
                foldfly(x0,x1,folded[k+j],p,gap);foldfly(x2,x3,folded[k+j],p,gap);
                foldfly(x0,x2,folded[k+i],p,gap);foldfly(x1,x3,folded[k+i],p,gap);
#endif
#else
                fly(x0,x1,w[k+j],p);fly(x2,x3,w[k+j],p);
                fly(x0,x2,w[k+i],p);fly(x1,x3,w[k+i],p);
#endif
                a[q->a].v=x0;a[q->b].v=x1;a[q->c].v=x2;a[q->d].v=x3;
            }
        }
    }
};
// D[n,y<z,real/imag]. Store both a canonical value and its Shoup quotient.
struct Small {U a,b;};
static_assert(sizeof(Small)==16);
inline R by(R x,Small w,R p){
    R ah=hi(x),b=rep(w.b),bh=rep(w.b>>32);
    R q=half(ah,bh)+hi(half(ah,b))+hi(half(x,bh));
    return prod(x,rep(w.a))-prod(q,p);
}
#if defined(FC_SPLIT) && FC_STYLE >= 1
// The quotient is floor(v 2^64 / p). For p=2^60-c, fold once at 60
// bits and compare the residual to p. The second quotient is at most 1.
inline U shoup(U v,U p) {
    U c=(U(1)<<60)-p;
    if(c>=(U(1)<<24))return (W(v)<<64)/p;
    W u=W(v)*(16*c);
    U t=u>>60;
    return (v<<4)+t+U(u-W(t)*p>=p);
}
void batch_digits(const Plan& f,const U* src,U* out,bool single){
    int m=f.m,n=f.n,F=n*(n-1)/2;
    Index I(m);
    Plane a(n*n);
    std::vector<U> split(2*I.total);
    Mult rot(f.kappa(),f.p);
    for(int t=0;t<I.total;t++){
        U x=src[t],y=rot(src[I.total+t]);
        split[t]=add(x,y,f.p);split[I.total+t]=sub(x,y,f.p);
    }
    for(int r=0;r<(single?1:2);r++)for(int b=0;b<m;b+=8){
        for(auto& v:a)v.v=rep(0);
        const U* data=split.data()+r*I.total;
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            alignas(64) U values[8];
            for(int h=0;h<8;h++){
                int x=b+h,s=1;
                if(x==i||x==j){values[h]=0;continue;}
                U v=data[I.sorted(x,i,j,s)];
                values[h]=s<0?neg(v,f.p):v;
            }
            R v=_mm512_load_si512(values);
            a[f.rev[i]*n+f.rev[j]].v=v;
            a[f.rev[j]*n+f.rev[i]].v=f.pv-v;
        }
        f.square(a.data(),false);
        auto dst=out+2ull*(r*m+b)*F;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,dst+=2){
            alignas(64) U values[8];
            _mm512_store_si512(values,canonical(a[i*n+j].v,f.pv));
            for(int h=0;h<8;h++){
                U v=values[h];
#if FC_STYLE >= 6
                double* dst_fp=reinterpret_cast<double*>(dst+2*h*F);
                double z=v<=f.p/2?double(v):-double(f.p-v);
                dst_fp[0]=z;dst_fp[1]=z/double(f.p);
#else
                dst[2*h*F]=v;dst[2*h*F+1]=shoup(v,f.p);
#endif
            }
        }
    }
}
#endif
void digits(const Plan& f,const U* src,int first,int stop,U* out){
    int m=f.m,n=f.n,F=n*(n-1)/2;
    Index I(m);
    std::vector<U> a(n*n);
#ifdef FC_SPLIT
    // Both channels of every input are evaluated with the same kappa.
    std::vector<U> times_i(I.total);
    Mult rot(f.kappa(),f.p);
    for(int t=0;t<I.total;t++)times_i[t]=rot(src[I.total+t]);
#endif
    for(int c=first;c<stop;c++){
        int row=c/2,part=c%2;
        const U* values=src+part*I.total;
        std::fill(a.begin(),a.end(),0);
        for(int y=0;y<m;y++)for(int z=y+1;z<m;z++)if(y!=row&&z!=row){
            int s,idx=I.sorted(row,y,z,s);
#ifdef FC_SPLIT
            U v=part?sub(src[idx],times_i[idx],f.p):add(src[idx],times_i[idx],f.p);
#else
            U v=values[idx];
#endif
            if(s<0)v=neg(v,f.p);
            a[f.rev[y]*n+f.rev[z]]=v;a[f.rev[z]*n+f.rev[y]]=neg(v,f.p);
        }
        f.square_scalar(a.data());
        U* d=out+4ull*row*F+2*part;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,d+=4){
            U v=a[i*n+j];d[0]=v;d[1]=(W(v)<<64)/f.p;
        }
    }
}
void finish_plane(const Plan& f,Cell* sum,U* target){
    int n=f.n,m=f.m;R p=f.pv;
    Plane a(n*n);
    Tw norm(power(n*n,f.p-2,f.p),f.p);
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
        R x=trim(norm(sum[alt2(n,i,j)].v,p),p);
        a[f.rev[i]*n+f.rev[j]].v=x;a[f.rev[j]*n+f.rev[i]].v=p-x;
    }
    f.square(a.data(),true);
    for(int i=0;i<n;i++)for(int j=0;j<m;j++){
        R x=canonical(a[i*n+j].v,p),y=canonical(a[i*n+j+m].v,p);
        x=minus(x,plus(y,y,p),p);
        if(j)x=plus(x,canonical(a[i*n+j+m-1].v,p),p);
        a[i*n+j].v=x;
    }
    f.fold(a.data());
    for(int i=0;i<m;i++)for(int j=0;j<m;j++)_mm512_storeu_si512(target+8*(i*m+j),a[i*n+j].v);
}
// Every forward application uses the first main gadget row. Write its
// off-diagonal spectrum into its original allocation plus the difference
// in lengths. This row is always read through the fast branch below.
void promote(const Plan& f,U* table,U* extra,int component,int block){
    int m=f.m,n=f.n,F=n*(n-1)/2,pad=(pair_count(m)+7)&~7;
    SymSquare s(f);
    Plane a(n*(n+1)/2);
    for(int r=0;r<2;r++)for(int u=0;u<m;u++){
        size_t row=((component*2+r)*m*m+(block*m+u)*8);
        U* first=table+row*pad;
        U* last=extra+row*(F-pad);
        s.act(first,a.data());
        int k=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++){
            U* v=k<pad?first+8*k:last+8*(k-pad);
            _mm512_storeu_si512(v,a[tri(n,i,j)].v);
        }
    }
}
#if FC_STYLE >= 6
#include "fma_pair.hpp"
#endif
void contract(const Plan& f,int k0,int k1,const U* W0,const U* D0,int component,int block,
              U* out,size_t wstep,size_t dstep,int stored=-1,const U* extra=nullptr){
    int m=f.m,n=f.n,F=n*(n-1)/2,pad=(pair_count(m)+7)&~7;
    R p=f.pv,p4=p+p+p+p;
    SymSquare s(f);
    Plane a(n*(n+1)/2),b(F*2);
#if defined(FC_SPLIT) && FC_STYLE >= 1
    for(int r=0;r<2;r++)for(int k=k0;k<k1;k++)for(int u=0;u<m;u++){
        const U* d0=D0+k*dstep+(r*m+u)*F*2;
        {
#else
    for(int k=k0;k<k1;k++)for(int u=0;u<m;u++){
        const U* d0=D0+k*dstep+u*F*4;
        for(int r=0;r<2;r++){
#endif
            const U* w0=W0+k*wstep+((component*2+r)*m*m+(block*m+u)*8)*pad;
#if defined(FC_SPLIT) && FC_STYLE >= 1
            if(k==stored){
                const U* tail=extra+((component*2+r)*m*m+(block*m+u)*8)*(F-pad);
                Cell* acc=b.data()+r*F;
                auto accumulate=[&](const U* base,int first,int stop){
                    for(int j=first;j<stop;j++){
                        R v=_mm512_loadu_si512(base+8*(j-first));
                        R y=by(v,{d0[2*j],d0[2*j+1]},p);
                        acc[j].v=trim(acc[j].v+y,p4);
                    }
                };
                accumulate(w0,0,pad);
                accumulate(tail,pad,F);
                continue;
            }
#endif
            s.act(w0,a.data());
#ifdef FC_SPLIT
            Cell* acc=b.data()+r*F;
            constexpr int step=FC_STYLE>=1?2:4;
            const U* d=d0+(FC_STYLE>=1?0:2*r);
            for(int i=0;i<n;i++){
                auto t=&a[tri(n,i,i)+1];
                for(int j=i+1;j<n;j++,t++,d+=step,acc++){
                    acc->v=trim(acc->v+by(t->v,{d[0],d[1]},p),p4);
                }
            }
#else
            Cell* left=b.data(),*right=left+F;
            const U* d=d0;
            for(int i=0;i<n;i++){
                auto t=&a[tri(n,i,i)+1];
                for(int j=i+1;j<n;j++,t++,d+=4,left++,right++){
                    R v=t->v;
                    R x=by(v,{d[0],d[1]},p),y=by(v,{d[2],d[3]},p);
                    left->v=trim(left->v+(r?p4-y:x),p4);
                    right->v=trim(right->v+(r?x:y),p4);
                }
            }
#endif
        }
    }
#ifdef FC_SPLIT
    // Recover a=(u+v)/2, b=(u-v)/2kappa. Recombine at the very end.
    U inv2=(f.p+1)/2;
    Tw half(inv2,f.p),inv_i(W(inv2)*(f.p-f.kappa())%f.p,f.p);
    for(int j=0;j<F;j++){
        R u=b[j].v,v=b[F+j].v;
        b[j].v=half(u+v,p);
        b[F+j].v=inv_i(u+p4-v,p);
    }
#endif
    for(int r=0;r<2;r++)finish_plane(f,b.data()+r*F,out+((r*2+component)*m+block*8)*m*m);
}
}
extern "C" int fc_digits(int m,U p,U root,const U* src,int first,int stop,U* out){
    if(!fc::ok(m,p,root)||first<0||stop>2*m||first>=stop)return 3;
    fc::Plan f(m,p,root);
#if defined(FC_SPLIT) && FC_STYLE >= 1
    if(first||(stop!=2*m && !(FC_STYLE==9 && stop==m)))return 6;
#if FC_STYLE >= 6
    if(!fc::certified(m,p))return 15;
#endif
    fc::batch_digits(f,src,out,stop==m);
#else
    fc::digits(f,src,first,stop,out);
#endif
    return 0;
}
extern "C" int fc_contract(int m,U p,U root,int k0,int k1,const U* weight,const U* digits,
                           int component,int block,U* out,size_t ws,size_t ds){
    if(!fc::ok(m,p,root)||k0<0||k1<=k0||component<0||component>=2||block<0||block>=m/8)return 4;
#if FC_STYLE == 2 || FC_STYLE == 4 || FC_STYLE == 5
    if((U(1)<<60)-p>=(U(1)<<24))return 7;
#endif
    fc::Plan f(m,p,root);
#if FC_STYLE >= 6
    if(!fc::certified(m,p))return 15;
    fc::contract_fp(f,k0,k1,weight,digits,component,block,out,ws,ds);
#else
    fc::contract(f,k0,k1,weight,digits,component,block,out,ws,ds);
#endif
    return 0;
}
extern "C" int fc_join(int m,U p,const U* planes,U* out){
    if(m<8||m>64||m%8||p>=U(1)<<60)return 5;
    for(int r=0;r<4;r++){
        auto at=[&](int i,int j,int k){return planes[((i/8*m+j)*m+k)*8+i%8];};
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++)
            *out++=add(sub(at(i,j,k),at(j,i,k),p),at(k,i,j),p);
        planes+=m*m*m;
    }
    return 0;
}

// Add P*G^r*D(Z) to the c1 result by using the constant of the other
// two variables. The three cyclic placements then produce exactly D(Z).
// One call per prepared evaluation-key row and auxiliary prime.
extern "C" int fc_diagonal(int m,U p,U root,const int64_t* Z,U factor,U* out){
    if(!fc::ok(m,p,root)||factor>=p)return 8;
    int pad=(fc::pair_count(m)+7)&~7;
    Mult mul(factor,p),rot(power(root,m/2,p),p);
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
        auto offset=((i/8*m+j)*8)*pad+(i%8);
        U a=fc::residue(Z[i*m+j],p),b=fc::residue(Z[m*m+i*m+j],p);
#ifdef FC_SPLIT
        U v=rot(b);
        b=sub(a,v,p);a=add(a,v,p);
#endif
        U& x=out[2*m*m*pad+offset];U& y=out[3*m*m*pad+offset];
        x=add(x,mul(a),p);y=add(y,mul(b),p);
    }
    return 0;
}

// Convert the real and imaginary matrices from a CRT product T*u to T.
// The residue modulo u selects the nearest quotient. This operation
// must precede splitting into the two finite-field channels.
extern "C" int fc_drop_pair(int m,U p,U root,U u,int component,const U* rem,U* out){
    if(!fc::ok(m,p,root)||u==p||u<=p/2||u>=2*p||u%2==0||
       component<0||component>1||!rem||!out)return 9;
    const size_t count=size_t(m)*m*((fc::pair_count(m)+7)&~7);
    Mult down(power(u%p,p-2,p),p),rot(power(root,m/2,p),p);
    size_t off=2*component*count;
    auto quotient=[&](size_t j){
        U r=rem[j];
        // The caller enforces u<2p, hence |center_u(r)| < p.
        U centered=r<=u/2?r:p-(u-r);
        return down(sub(out[j],centered,p));
    };
    for(size_t i=0;i<count;i++){
        U a=quotient(off+i),b=rot(quotient(off+count+i));
        out[off+i]=add(a,b,p);
        out[off+count+i]=sub(a,b,p);
    }
    return 0;
}

extern "C" int fc_promote(int m,U p,U root,U* table,U* extra,int component,int block){
#if defined(FC_SPLIT) && (FC_STYLE == 4 || FC_STYLE == 5)
    if(!fc::ok(m,p,root)||!table||!extra||component<0||component>=2||block<0||block>=m/8
        ||(U(1)<<60)-p>=(U(1)<<24))return 11;
    fc::Plan f(m,p,root);
    fc::promote(f,table,extra,component,block);
    return 0;
#elif FC_STYLE == 9
    if(!fc::ok(m,p,root)||!fc::certified(m,p)||!table||!extra||component<0||component>=2||block<0||block>=m/8)return 11;
    fc::Plan f(m,p,root);
    return fc::promote_fp(f,table,extra,component,block);
#else
    return 12;
#endif
}
extern "C" int fc_contract_stored(int m,U p,U root,int k0,int k1,const U* weight,const U* digits,
                                  int component,int block,U* out,size_t ws,size_t ds,int stored,const U* extra){
#if defined(FC_SPLIT) && (FC_STYLE == 4 || FC_STYLE == 5)
    if(!fc::ok(m,p,root)||k0<0||k1<=k0||component<0||component>=2||block<0||block>=m/8
       ||stored<k0||stored>=k1||!extra||(U(1)<<60)-p>=(U(1)<<24))return 13;
    fc::Plan f(m,p,root);
    fc::contract(f,k0,k1,weight,digits,component,block,out,ws,ds,stored,extra);
    return 0;
#elif FC_STYLE == 9
    if(!fc::ok(m,p,root)||!fc::certified(m,p)||k0<0||k1<=k0||component<0||component>=2||block<0||
       block>=m/8||stored<k0||stored>=k1||!extra)return 13;
    fc::Plan f(m,p,root);
    fc::contract_fp(f,k0,k1,weight,digits,component,block,out,ws,ds,stored,extra);
    return 0;
#else
    return 14;
#endif
}
#if FC_STYLE == 9
extern "C" int fc_compact(U p,const U* w,U* out,int block){
    if(!fc::certified(64,p)||!w||!out||block<0||block>=32)return 3;
    return fc::compact_table(w,out,p,64*block,64*block+64);
}
#endif

#if FC_STYLE == 9
extern "C" int fc_scale_compact(U p,U scale,U* w,U* out,int block){
    if(!fc::certified(64,p)||!w||!out||block<0||block>=32||scale>=p)return 3;
    // Apply the public scalar only after the division in fc_drop_pair.
    Mult by(scale,p);
    for(int r=block*64;r<(block+1)*64;r++){
        U* row=w+size_t(r)*1960*8;
        for(int j=0;j<1953*8;j++)row[j]=by(row[j]);
    }
    return fc::compact_table(w,out,p,64*block,64*block+64);
}
extern "C" int fc_verify_shared(U p,U scale,const U* saved,const U* actual){
    if(!saved||!actual||!fc::certified(64,p)||scale>=p)return 1;
    Mult by(scale,p);
    for(int i=0;i<41664;i++)
        if(saved[41664+i] || actual[41664+i] || by(saved[i])!=actual[i])return 2;
    return 0;
}
#endif

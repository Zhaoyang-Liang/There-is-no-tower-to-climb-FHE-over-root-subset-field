#pragma once
// Exact 8-way batches. One prime, identical twiddles, eight independent rows.
// Shoup quotient omits 3 low pieces, whose sum is < 3. Therefore for
// 0 <= x <= 4p < 2^64 an unreduced multiply is in [0,4p) and fits in u64.
#include <immintrin.h>
#include <stdexcept>
#include <memory>
namespace vec8 {
using R=__m512i;
struct alignas(64) Cell {R v;};
inline R rep(U q){return _mm512_set1_epi64(q);}
inline R hi(R x){return _mm512_srli_epi64(x,32);}
inline R half(R x,R y){return _mm512_mul_epu32(x,y);}
inline R prod(R x,R y){return _mm512_mullo_epi64(x,y);}
inline R trim(R x,R p){return _mm512_min_epu64(x,x-p);}
inline R plus(R x,R y,R p){return trim(x+y,p);}
inline R minus(R x,R y,R p){return trim(x+(p-y),p);}
struct Tw {
    U w,t,top;
    Tw(U a,U p):w(a),t((W(a)<<64)/p),top(t>>32){}
    inline R operator()(R a,R p)const{
        R b=rep(t),bh=rep(top),ah=hi(a);
        R q=half(ah,bh)+hi(half(ah,b))+hi(half(a,bh));
        R z=prod(a,rep(w))-prod(q,p);
        return trim(z,p+p);
    }
};
inline void fly(R&x,R&y,const Tw&t,R p){
    R u=trim(x,p+p),v=t(y,p);x=u+v;y=u+(p+p)-v;
}
inline R canonical(R x,R p){return trim(trim(trim(x,(p+p)+(p+p)),p+p),p);}
inline void bfly(R(&b)[8],const Tw &i,const Tw&j,const Tw&k,R p){
    #pragma GCC unroll 4
    for(int t=0;t<8;t+=2)fly(b[t],b[t+1],k,p);
    #pragma GCC unroll 2
    for(int t=0;t<8;t+=4){fly(b[t],b[t+2],j,p);fly(b[t+1],b[t+3],j,p);}
    #pragma GCC unroll 4
    for(int t=0;t<4;t++)fly(b[t],b[t+4],i,p);
}
inline R load(const Cell* a,wedge::Slot s,R p4){
    return s.value<0?p4-a[~s.value].v:a[s.value].v;
}
inline void save(Cell* a,wedge::Slot s,R x,R p4){
    if(s.value<0)a[~s.value].v=p4-x;else a[s.value].v=x;
}
inline R gather(const U*base,int step){
    return _mm512_setr_epi64(base[0],base[step],base[2*step],base[3*step],base[4*step],base[5*step],base[6*step],base[7*step]);
}
inline std::vector<Tw> table(int m,int h,U p,U omega){
    U f=power(omega,m/h,p),z=1;
    std::vector<Tw> w;w.reserve(m);
    for(int i=0;i<m;i++){
        if(i%h==0)z=1;
        w.emplace_back(z,p);z=W(z)*f%p;
    }
    return w;
}
inline R collect(const U* base,int step,const int* offset){
    if(!offset)return gather(base,step);
    return _mm512_setr_epi64(base[offset[0]],base[offset[1]],base[offset[2]],base[offset[3]],base[offset[4]],base[offset[5]],base[offset[6]],base[offset[7]]);
}
inline void alt(Cell* a,int n,const U* xs,int step,U mod,U omega,const int*off=nullptr){
    const auto& pl=wedge::plan(n);
    const auto& first=pl.stages[0];int m=n/2;
    const R p=rep(mod),p4=rep(4*mod);
    for(auto& r:first.pairs)for(auto slot:r.id)a[slot.value<0?~slot.value:slot.value].v=rep(0);
    for(auto q:pl.rev){
        R v=collect(xs++,step,off);
        int i=q.value;if(i<0){v=p-v;i=~i;}
        for(auto x:first.blocks[i].id)a[x.value].v=v;
    }
    for(size_t t=1;t<pl.stages.size();t++){
        const auto& s=pl.stages[t];auto w=table(m,s.h,mod,omega);
        auto z=s.blocks.data();
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++,z++){
            R b[8];
            #pragma GCC unroll 8
            for(int h=0;h<8;h++)b[h]=load(a,z->id[h],p4);
            bfly(b,w[i],w[j],w[k],p);
            #pragma GCC unroll 8
            for(int h=0;h<8;h++)save(a,z->id[h],b[h],p4);
        }
        auto q=s.pairs.data();
        for(int i=0;i<m;i++){
            Tw det(neg(add(w[i].w,w[i].w,mod),mod),mod);
            for(int j=0;j<m;j++)if(i!=j){
                R x=load(a,q->id[0],p4),y=load(a,q->id[1],p4);
                fly(x,y,w[j],p);
                save(a,q->id[0],det(x,p),p4);save(a,q->id[1],det(y,p),p4);
                ++q;
            }
        }
    }
}
inline void pair3(R&x,R&y,R&z,const Tw&u,const Tw&v,R p){
    R a=canonical(x,p),b=trim(u(y,p),p),c=trim(v(z,p),p);
    R t=plus(b,b,p),s=plus(a,c,p);
    x=plus(s,t,p);y=minus(a,c,p);z=minus(s,t,p);
}
inline void symmetric(Cell*a,const Index&S,int n,const U* xs,int step,U mod,U omega,const int* off=nullptr,bool mont=false){
    const auto& stages=symlayer::plan(n).stages;
    int m=n/2;auto rev=reversal(n);
    const R p=rep(mod);
    for(auto& slot:stages[0].sng)a[slot[0]].v=rep(0);
    for(auto& slot:stages[0].dbl)a[slot[0]].v=rep(0);
    for(auto& slot:stages[0].tri)a[slot[0]].v=rep(0);
    Tw adj((W(1)<<64)%mod,mod);
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
        R x=collect(xs++,step,off);
        a[sym(S,rev[k-2],rev[j-1],rev[i])].v=mont?trim(adj(x,p),p):x;
    }
    for(auto& slot:stages[0].tri)for(int x:slot)a[x].v=a[slot[0]].v;
    for(auto& slot:stages[0].dbl)for(int x:slot)a[x].v=a[slot[0]].v;
    for(auto& slot:stages[0].sng)for(int x:slot)a[x].v=a[slot[0]].v;
    for(size_t t=1;t<stages.size();t++){
        auto&s=stages[t];auto w=table(m,s.h,mod,omega);
        auto ptr=s.tri.data();auto db=s.dbl.data();
        for(int i=0;i<m;i++){
            Tw t2(W(w[i].w)*w[i].w%mod,mod),t3(W(t2.w)*w[i].w%mod,mod);
            auto row=s.sng[i];
            R x=canonical(a[row[0]].v,p),y=trim(w[i](a[row[1]].v,p),p);
            R z=trim(t2(a[row[2]].v,p),p),r=trim(t3(a[row[3]].v,p),p);
            R y3=plus(plus(y,y,p),y,p),z3=plus(plus(z,z,p),z,p);
            a[row[0]].v=plus(plus(x,y3,p),plus(z3,r,p),p);
            a[row[1]].v=minus(plus(x,y,p),plus(z,r,p),p);
            a[row[2]].v=plus(minus(minus(x,y,p),z,p),r,p);
            a[row[3]].v=minus(plus(minus(x,y3,p),z3,p),r,p);
            for(int j=0;j<m;j++)if(j!=i){
                R q[6];
                for(int r=0;r<6;r++)q[r]=a[(*db)[r]].v;
                pair3(q[0],q[1],q[2],w[i],t2,p);pair3(q[3],q[4],q[5],w[i],t2,p);
                for(int r=0;r<3;r++)fly(q[r],q[r+3],w[j],p);
                for(int r=0;r<6;r++)a[(*db)[r]].v=q[r];
                ++db;
                if(i<j)for(int k=j+1;k<m;k++,ptr++){
                    R b[8];
                    #pragma GCC unroll 8
                    for(int r=0;r<8;r++)b[r]=a[(*ptr)[r]].v;
                    bfly(b,w[i],w[j],w[k],p);
                    #pragma GCC unroll 8
                    for(int r=0;r<8;r++)a[(*ptr)[r]].v=b[r];
                }
            }
        }
    }
    for(int i=0;i<S.total;i++)a[i].v=canonical(a[i].v,p);
}
}

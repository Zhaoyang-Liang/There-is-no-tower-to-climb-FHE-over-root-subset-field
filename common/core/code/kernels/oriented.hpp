#pragma once
#include <stdexcept>
// At a fixed butterfly height h the signs of the induced 8-block depend
// only on which of i/h, j/h, k/h are equal. There are at most four masks.
namespace orient {
struct Block { int a[8]; uint8_t i,j,k,pad; };
struct Group{unsigned mask=0;std::vector<Block> v;};
struct Level {
    std::array<Group,4> g;
    explicit Level(const wedge::Stage&s,int m){
        auto b=s.blocks.data();int h=s.h;
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++,b++){
            auto& r=g[int(i/h==j/h)+2*int(j/h==k/h)];
            Block x{};unsigned bits=0;x.i=i;x.j=j;x.k=k;
            for(int t=0;t<8;t++){int a=b->id[t].value;if(a<0){a=~a;bits|=1u<<t;}x.a[t]=a;}
            if(r.v.empty())r.mask=bits;
            if(r.mask!=bits)throw std::runtime_error("mask");
            r.v.push_back(x);
        }
    }
};
static constexpr unsigned orientation(int eq){
    unsigned mask=0;
    for(int t=0;t<8;t++){
        int i=t>>2,j=(t>>1)&1,k=t&1;
        int sign=bool(eq&1)*i*(1-j)+bool(eq&2)*j*(1-k)+(eq==3)*i*(1-k);
        mask|=(sign&1)<<t;
    }
    return mask;
}
struct Plan{
    std::vector<Level> levels;
    Plan(const wedge::Plan&pl){
        for(auto&s:pl.stages)levels.emplace_back(s,pl.m);

    }
};
static const Plan& get(const wedge::Plan& pl){
    static std::mutex lock;
    static std::unique_ptr<Plan> v[65];
    std::lock_guard<std::mutex> guard(lock);
    if(!v[pl.m])v[pl.m].reset(new Plan(pl));
    return *v[pl.m];
}
template<unsigned sign> inline void pass(const Group& g,U*__restrict a,const Mult *__restrict w,U p2){
    U p4=2*p2;
    if(!g.v.empty() && sign!=g.mask)throw std::runtime_error("wrong sign pattern");
    for(auto& z:g.v){
        U v[8];
        #pragma GCC unroll 8
        for(int t=0;t<8;t++){U x=a[z.a[t]];v[t]=((sign>>t)&1)?p4-x:x;}
        auto&i=w[z.i];auto&j=w[z.j];auto&k=w[z.k];
        for(int t=0;t<8;t+=2)wedge::fly(v[t],v[t+1],k,p2);
        for(int t=0;t<8;t+=4){wedge::fly(v[t],v[t+2],j,p2);wedge::fly(v[t+1],v[t+3],j,p2);}
        for(int t=0;t<4;t++)wedge::fly(v[t],v[t+4],i,p2);
        #pragma GCC unroll 8
        for(int t=0;t<8;t++)a[z.a[t]]=((sign>>t)&1)?p4-v[t]:v[t];
    }
}
static void stage(U* a,const wedge::Stage&s,const Level& lv,int m,U p,U omega){
    U p2=p+p,p4=p2+p2;
    std::vector<Mult> w;
    U step=power(omega,m/s.h,p);
    U u=1;w.reserve(m);
    for(int i=0;i<m;i++){
        if(i%s.h==0)u=1; w.emplace_back(u,p);u=W(u)*step%p;
    }
    pass<orientation(0)>(lv.g[0],a,w.data(),p2);
    pass<orientation(1)>(lv.g[1],a,w.data(),p2);
    pass<orientation(2)>(lv.g[2],a,w.data(),p2);
    pass<orientation(3)>(lv.g[3],a,w.data(),p2);
    auto q=s.pairs.data();
    for(int i=0;i<m;i++){
        Mult det(neg(add(w[i].w,w[i].w,p),p),p);
        for(int j=0;j<m;j++)if(i!=j){
            U x=q->id[0].read(a,p4),y=q->id[1].read(a,p4);
            wedge::fly(x,y,w[j],p2);
            q->id[0].write(a,wedge::mul(x,det),p4);q->id[1].write(a,wedge::mul(y,det),p4);q++;
        }
    }
}
static bool transform(std::vector<U>& a,const U* digits,const Index&A,U p,U omega,int mode){
    const auto& pl=wedge::plan(A.n);const auto& f=get(pl);
    U active=0;
    for(int t=0;t<choose3(pl.m);t++)active|=digits[t];
    if(!active)return false;
    auto& initial=pl.stages[0].blocks;
    const U* r=digits;
    for(auto q:pl.rev){
        U v=*r++;int i=q.value;if(i<0){v=p-v;i=~i;}
        for(auto x:initial[i].id)a[x.value]=v;
    }
    for(auto q:pl.stages[0].pairs){a[q.id[0].value]=0;a[q.id[1].value]=0;}
    for(size_t i=1;i<pl.stages.size();i++)stage(a.data(),pl.stages[i],f.levels[i],pl.m,p,omega);
    return true;
}
}

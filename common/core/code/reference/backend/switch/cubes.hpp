#include <memory>
// Exterior FFT on triples. For each stage, disjoint pairs span 2D blocks.
// Use the induced decomposition into 8-dimensional and 2-dimensional blocks.
namespace wedge {
struct Slot {
    int value;
    static Slot get(const Index& A,int x,int y,int z) {
        int s; int id=A.sorted(x,y,z,s);
        return {s>0?id:~id};
    }
    U read(const U* a,U p4)const{return value<0?p4-a[~value]:a[value];}
    void write(U* a,U v,U p4)const{if(value<0)a[~value]=p4-v;else a[value]=v;}
};
struct Eight { Slot id[8]; };
struct Two { Slot id[2]; };
struct Stage {
    int h;
    std::vector<Eight> blocks;
    std::vector<Two> pairs;
    Stage(const Index& A,int h):h(h){
        int m=A.n/2;
        auto lo=[&](int i){return i+(i/h)*h;};
        blocks.reserve(choose3(m));pairs.reserve(m*(m-1));
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
            Eight B;
            for(int t=0;t<8;t++)B.id[t]=Slot::get(A,lo(i)+h*(t>>2),lo(j)+h*((t>>1)&1),lo(k)+h*(t&1));
            blocks.push_back(B);
        }
        for(int i=0;i<m;i++)for(int j=0;j<m;j++)if(i!=j)
            pairs.push_back(Two{{Slot::get(A,lo(i),lo(i)+h,lo(j)),Slot::get(A,lo(i),lo(i)+h,lo(j)+h)}});
    }
};
struct Plan {
    int m;
    std::vector<Stage> stages;
    std::vector<Slot> rev;
    Plan(int n):m(n/2){
        Index A(n),S(m);
        auto r=reversal(m);
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++)
            rev.push_back(Slot::get(S,r[i],r[j],r[k]));
        for(int h=1;h<n;h*=2)stages.emplace_back(A,h);
    }
};
static const Plan& plan(int n){
    static std::mutex lock;
    static std::unique_ptr<Plan> plans[129];
    std::lock_guard<std::mutex> g(lock);
    if(!plans[n])plans[n].reset(new Plan(n));
    return *plans[n];
}
// Lazy representatives in [0,4p]. Multiplier output is in [0,2p).
inline U mul(U a,const Mult& w){return a*w.w-U((W(a)*w.t)>>64)*w.p;}
inline void fly(U& x,U& y,const Mult& w,U p2){
    U a=x>=p2?x-p2:x,b=mul(y,w);
    x=a+b;y=a+p2-b;
}
static void stage(U* a,const Stage& s,int m,U p,U omega){
    U p2=p+p,p4=p2+p2;
    std::vector<Mult> w;
    U step=power(omega,m/s.h,p);
    U u=1;w.reserve(m);
    for(int i=0;i<m;i++){
        if(i%s.h==0)u=1; w.emplace_back(u,p);u=W(u)*step%p;
    }
    auto ptr=s.blocks.data();
    for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++,ptr++){
        U v[8];
        for(int t=0;t<8;t++)v[t]=ptr->id[t].read(a,p4);
        for(int t=0;t<8;t+=2)fly(v[t],v[t+1],w[k],p2);
        for(int t=0;t<8;t+=4){fly(v[t],v[t+2],w[j],p2);fly(v[t+1],v[t+3],w[j],p2);}
        for(int t=0;t<4;t++)fly(v[t],v[t+4],w[i],p2);
        for(int t=0;t<8;t++)ptr->id[t].write(a,v[t],p4);
    }
    auto q=s.pairs.data();
    for(int i=0;i<m;i++){
        Mult det(neg(add(w[i].w,w[i].w,p),p),p);
        for(int j=0;j<m;j++)if(i!=j){
            U x=q->id[0].read(a,p4),y=q->id[1].read(a,p4);
            fly(x,y,w[j],p2);
            q->id[0].write(a,mul(x,det),p4);q->id[1].write(a,mul(y,det),p4);q++;
        }
    }
}
static bool transform(std::vector<U>& a,const U* digits,const Index&A,U p,U omega,int mode){
    int m=A.n/2;
    const auto& pl=plan(A.n);
    std::fill(a.begin(),a.end(),0);
    bool active=false;
    // After bit reversal, the only occupied input in each cube is 000.
    auto& initial=pl.stages[0].blocks;
    for(auto q:pl.rev){
        U v=*digits++;
        if(!v)continue;
        active=true;
        int i=q.value;if(i<0){v=p-v;i=~i;}
        for(auto x:initial[i].id)a[x.value]=v;
    }
    if(!active)return false;
    if(mode==1){
        for(int h=2;h<A.n;h*=2){
            U step=power(omega,m/h,p);
            for(int b=0;b<A.n;b+=2*h){
                U w=1;for(int j=0;j<h;j++,w=W(w)*step%p)
                    alt_butterfly(a,A,b+j,b+j+h,w,p);
            }
        }
    }else{
        for(size_t i=1;i<pl.stages.size();i++)stage(a.data(),pl.stages[i],m,p,omega);
        if(mode==2) for(U& x:a){if(x>=4*p)x-=4*p;if(x>=2*p)x-=2*p;if(x>=p)x-=p;}
        // mode 3: the Montgomery contraction below accepts [0,4p] and a key <p.
    }
    return true;
}
}

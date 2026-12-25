#pragma once
// Reorder the same disjoint butterfly blocks. Small widths preserve the high
// prefix of each coordinate. Large widths preserve the low suffix. Group on
// the unordered triple of prefixes or suffixes, respectively, in each pass.
namespace cache8 {
using namespace vec8;
struct Job {
    int idx[8];
    unsigned char i,j,k,level;
};
struct Init {
    int src,idx[8],size;
};
struct Group{
    std::vector<Init> init;
    std::vector<Job> cube,pair,single;
    // Types must be interleaved in level order. At a given level they commute.
    std::vector<std::array<int,3>> stop;
    void mark(){stop.push_back({int(cube.size()),int(pair.size()),int(single.size())});}
};
struct Plan {
    int n,cut;
    bool symmetric;
    std::vector<Group> first,last;
    Plan(int n,bool symm,int cut):n(n),cut(cut),symmetric(symm){
        int m=n/2;
        if(cut<2||cut>n||(cut&(cut-1)))throw std::runtime_error("group size");
        const auto& a=wedge::plan(n);const auto& s=symlayer::plan(n);
        Index g(n/cut+2),h(cut+2),src(m);auto rev=reversal(m);
        first.resize(g.total);last.resize(h.total);
        for(int l=0;(1<<l)<n;l++){
            int w=1<<l;
            auto lo=[&](int t){return t+(t/w)*w;};
            auto group=[&](int i,int j,int k)->Group&{
                int u=lo(i),v=lo(j),z=lo(k);
                if(w<cut)return first[sym(g,u/cut,v/cut,z/cut)];
                else return last[sym(h,u%cut,v%cut,z%cut)];
            };
            auto emit=[&](int i,int j,int k,const int* ix,int count){
                auto&gr=group(i,j,k);
                if(l==0){
                    Init u{};u.size=count;std::copy_n(ix,count,u.idx);
                    int b=rev[i],c=rev[j],d=rev[k];
                    int sign=1;
                    if(b>c){std::swap(b,c);sign=-sign;}
                    if(c>d){std::swap(c,d);sign=-sign;}
                    if(b>c){std::swap(b,c);sign=-sign;}
                    if(symmetric)u.src=d<m-2?src(b,c+1,d+2):src.total;
                    else if(b==c||c==d)u.src=src.total;
                    else u.src=sign>0?src(b,c,d):~src(b,c,d);
                    gr.init.push_back(u);
                }else{
                    Job x{};x.i=i;x.j=j;x.k=k;x.level=l;
                    std::copy_n(ix,count,x.idx);
                    (count==8?gr.cube:count==4?gr.single:gr.pair).push_back(x);
                }
            };
            size_t t=0,d=0;
            for(int i=0;i<m;i++){
                if(symmetric)emit(i,i,i,s.stages[l].sng[i].data(),4);
                for(int j=0;j<m;j++)if(j!=i){
                    int ix[8];
                    if(symmetric)emit(i,i,j,s.stages[l].dbl[d].data(),6);
                    else {
                        for(int z=0;z<2;z++)ix[z]=a.stages[l].pairs[d].id[z].value;
                        emit(i,i,j,ix,2);
                    }
                    d++;
                    if(i<j)for(int k=j+1;k<m;k++){
                        if(symmetric)emit(i,j,k,s.stages[l].tri[t].data(),8);
                        else{
                            for(int z=0;z<8;z++)ix[z]=a.stages[l].blocks[t].id[z].value;
                            emit(i,j,k,ix,8);
                        }
                        t++;
                    }
                }
            }
            if(l)for(auto& gr:(w<cut?first:last))gr.mark();
        }
    }
};
template<bool Sym,int Cut> const Plan& atlas(int n){
    static std::mutex mu;static std::unique_ptr<Plan> mem[129];
    std::lock_guard<std::mutex> g(mu);if(!mem[n])mem[n].reset(new Plan(n,Sym,std::min(Cut,n)));
    return *mem[n];
}
struct Coeff {
    std::vector<Tw> w,w2,w3,det;
    Coeff(int m,int h,U p,U root):w(table(m,h,p,root)){
        w2.reserve(m);w3.reserve(m);det.reserve(m);
        for(auto& x:w){
            w2.emplace_back(W(x.w)*x.w%p,p);w3.emplace_back(W(w2.back().w)*x.w%p,p);
            det.emplace_back(neg(add(x.w,x.w,p),p),p);
        }
    }
};
template<bool Sym,int Cut=16>
inline void batch(Cell* a,int n,const U* in,int step,U mod,U root,const int* offsets=nullptr,bool mont=false){
    const Plan& plan=atlas<Sym,Cut>(n);int m=n/2,N=choose3(m);
    std::vector<Coeff> tables;tables.reserve(7);
    for(int w=2;w<n;w*=2)tables.emplace_back(m,w,mod,root);
    R p=rep(mod),p4=rep(4*mod);
    Tw r((W(1)<<64)%mod,mod);
    for(auto which:{&plan.first,&plan.last})for(const auto& gr:*which){
        for(auto& node:gr.init){
            int t=node.src;R v=rep(0);
            if(t!=N){
                v=collect(in+(t<0?~t:t),step,offsets);
                if constexpr(!Sym){if(t<0)v=p-v;}
                if constexpr(Sym){if(mont)v=trim(r(v,p),p);}
            }
            for(int z=0;z<node.size;z++){
                int i=node.idx[z];a[i<0?~i:i].v=v;
            }
        }
        int cb=0,pb=0,sb=0;
        for(auto count:gr.stop){
            for(;cb<count[0];cb++){
                auto& q=gr.cube[cb];auto w=tables[q.level-1].w.data();
                R b[8];
                #pragma GCC unroll 8
                for(int h=0;h<8;h++){
                    if constexpr(Sym)b[h]=a[q.idx[h]].v;
                    else b[h]=load(a,{q.idx[h]},p4);
                }
                bfly(b,w[q.i],w[q.j],w[q.k],p);
                #pragma GCC unroll 8
                for(int h=0;h<8;h++){
                    if constexpr(Sym)a[q.idx[h]].v=b[h];
                    else save(a,{q.idx[h]},b[h],p4);
                }
            }
            for(;pb<count[1];pb++){
                auto&q=gr.pair[pb];auto& T=tables[q.level-1];auto i=q.i,j=q.k;
                if constexpr(Sym){
                    R b[6];for(int h=0;h<6;h++)b[h]=a[q.idx[h]].v;
                    pair3(b[0],b[1],b[2],T.w[i],T.w2[i],p);pair3(b[3],b[4],b[5],T.w[i],T.w2[i],p);
                    for(int h=0;h<3;h++)fly(b[h],b[h+3],T.w[j],p);
                    for(int h=0;h<6;h++)a[q.idx[h]].v=b[h];
                }else{
                    R x=load(a,{q.idx[0]},p4),y=load(a,{q.idx[1]},p4);
                    fly(x,y,T.w[j],p);
                    save(a,{q.idx[0]},T.det[i](x,p),p4);save(a,{q.idx[1]},T.det[i](y,p),p4);
                }
            }
            if constexpr(Sym)for(;sb<count[2];sb++){
                auto&q=gr.single[sb];auto& T=tables[q.level-1];auto i=q.i;
                R x=canonical(a[q.idx[0]].v,p),y=trim(T.w[i](a[q.idx[1]].v,p),p);
                R z=trim(T.w2[i](a[q.idx[2]].v,p),p),v=trim(T.w3[i](a[q.idx[3]].v,p),p);
                R y3=plus(plus(y,y,p),y,p),z3=plus(plus(z,z,p),z,p);
                a[q.idx[0]].v=plus(plus(x,y3,p),plus(z3,v,p),p);
                a[q.idx[1]].v=minus(plus(x,y,p),plus(z,v,p),p);
                a[q.idx[2]].v=plus(minus(minus(x,y,p),z,p),v,p);
                a[q.idx[3]].v=minus(plus(minus(x,y3,p),z3,p),v,p);
            }
        }
    }
    if constexpr(Sym)for(int i=0;i<choose3(n+2);i++)a[i].v=canonical(a[i].v,p);
}
}

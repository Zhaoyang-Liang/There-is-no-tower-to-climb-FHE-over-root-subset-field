#pragma once
// Exterior transform with eight bit lanes per weakly ordered triple.
// Input and output interfaces are conventional strictly increasing triples.
// The group action below reorders bits as well as applying the wedge sign.
#include <immintrin.h>
#include <array>
#include <memory>
#include <mutex>
#include <map>
#include <stdexcept>
#include <algorithm>
#include <vector>
namespace bitlane {
using V=__m512i;
struct alignas(64) Row { V v; };
inline V rep(U x){return _mm512_set1_epi64(x);}
inline V trim(V x,V q){return _mm512_min_epu64(x,x-q);}
inline V canonical(V x,V p){x=trim(x,p+p+p+p);return trim(trim(x,p+p),p);}
inline V hi(V x){return _mm512_srli_epi64(x,32);}
inline V half(V x,V y){return _mm512_mul_epu32(x,y);}
inline V mul(V x,V y){return _mm512_mullo_epi64(x,y);}
struct alignas(64) Tw {
    V w,t,high;
    void set(U a,U b,int axis,U p){
        __mmask8 mask=axis==0?0xf0:(axis==1?0xcc:0xaa);
        w=_mm512_mask_mov_epi64(rep(a),mask,rep(b));
        t=_mm512_mask_mov_epi64(rep((W(a)<<64)/p),mask,rep((W(b)<<64)/p));
        high=hi(t);
    }
    inline V operator()(V a,V p)const{
        // floor(a*t/2^64) minus at most two. With the Shoup remainder,
        // the exact nonnegative residue before trimming is strictly <4p.
        V x=hi(a);
        V q=half(x,high)+hi(half(x,t))+hi(half(a,high));
        return trim(mul(a,w)-mul(q,p),p+p);
    }
};
struct alignas(64) Fold60 {
    V a,b,c,d;
    void set(U x,U y,int axis,U p) {
        auto choose=[&](U x,U y){
            __mmask8 mask=axis==0?0xf0:(axis==1?0xcc:0xaa);
            return _mm512_mask_mov_epi64(rep(x),mask,rep(y));
        };
        V s=choose(x,y),t=choose((W(x)<<31)%p,(W(y)<<31)%p);
        a=s&rep((U(1)<<30)-1); b=t&rep((U(1)<<30)-1);
        c=_mm512_srli_epi64(s,30);d=_mm512_srli_epi64(t,30);
    }
    inline V operator()(V x,V p)const{
        // As in the two-axis path, 4p fits in two 31-bit pieces.
        // For a 60-bit prime with 2^60-p < 2^24, carry <2^32
        // and the last fold is below 3p.
        V y=_mm512_srli_epi64(x,31),z=x&rep((U(1)<<31)-1);
        V lo=half(z,a)+half(y,b),hi=half(z,c)+half(y,d);
        V u=(lo&rep((U(1)<<60)-1))+_mm512_slli_epi64(hi&rep((U(1)<<30)-1),30);
        V carry=_mm512_srli_epi64(lo,60)+_mm512_srli_epi64(hi,30);
        return trim(u+half(carry,rep(U(1)<<60)-p),p+p);
    }
};
template<bool Inverse,typename Twiddle>
inline void butterfly(V& a,V& b,const Twiddle& tw,V p){
    V x=trim(a,p+p);
    if constexpr(Inverse){
        V y=trim(b,p+p);a=x+y;b=tw(x+(p+p)-y,p);
    }else{
        V y=tw(b,p);a=x+y;b=x+(p+p)-y;
    }
}
constexpr int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
static inline int lane(int r,int k){
    int v=0;
    for(int j=0;j<3;j++)v=v*2+((k>>(2-perm[r][j]))&1);
    return v;
}
struct Slot { uint16_t at; uint8_t r,odd; };
struct Block { Slot slots[8];uint8_t i,j,k,skip; };
struct Repeated { int dst,src; };
struct Degree {int row;unsigned mask;};
struct Plan {
    int m,count,f;
    std::vector<Slot> initial;
    std::vector<int> scatter,edge;
#ifdef COSET_ORDER
    std::vector<std::array<int,2>> runs;
    std::vector<int> fringe,permutation;
#endif
    std::vector<Repeated> opposite;
    std::vector<Degree> check;
    std::vector<std::array<int,8>> fold;
    std::vector<std::vector<Block>> levels;
    Row load_order[6],save_order[6];
#ifdef SHORT_CUBE
    struct FirstBlock {int id[8]; unsigned mask,sign;};
    std::vector<FirstBlock> entry;
    Row turn[8];
    unsigned negturn[8]={};
#endif
    explicit Plan(int m):m(m),count(choose3(m+2)),f(choose3(2*m)){
        Index I(m+2),A(2*m);
        auto rev=reversal(m);
        for(int r=0;r<6;r++){
            alignas(64) U a[8],b[8];
            for(int j=0;j<8;j++){a[j]=lane(r,j);b[a[j]]=j;}
            load_order[r].v=_mm512_load_si512(a);save_order[r].v=_mm512_load_si512(b);
        }
        auto table=[&](int a,int b,int c){
            int value[3]={a,b,c},order[3]={0,1,2};unsigned odd=0;
            auto swap=[&](int x,int y){
                if(value[order[x]]>value[order[y]]){
                    std::swap(order[x],order[y]);odd^=1;
                }
            };
            swap(0,1);swap(1,2);swap(0,1);
            int r=0;while(perm[r][0]!=order[0]||perm[r][1]!=order[1])r++;
            int at=I(value[order[0]],value[order[1]]+1,value[order[2]]+2);
            return Slot{uint16_t(at),uint8_t(r),uint8_t(odd)};
        };
        initial.reserve(choose3(m));fold.reserve(choose3(m));
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int k=j+1;k<m;k++){
            initial.push_back(table(rev[i],rev[j],rev[k]));
            std::array<int,8> src;
            for(int t=0;t<8;t++){
                int u=i-(t>>2),v=j-((t>>1)&1),w=k-(t&1);
                if(u<0){src[t]=count*8;continue;}
                Slot s=table(rev[u],rev[v],rev[w]);
                int id=s.at*8+lane(s.r,t);
                src[t]=s.odd?~id:id;
            }
            fold.push_back(src);
        }
        scatter.reserve(f);
        for(int i=0;i<2*m;i++)for(int j=i+1;j<2*m;j++)for(int k=j+1;k<2*m;k++){
            int at=I(i>>1,(j>>1)+1,(k>>1)+2);
            scatter.push_back(at*8+4*(i&1)+2*(j&1)+(k&1));
        }
        for(int a=0;a<m;a++)for(int b=a;b<m;b++)for(int c=b;c<m;c++){
            int at=I(a,b+1,c+2);
            unsigned mask=(rev[a]>=m-3?0xf0:0)|(rev[b]>=m-3?0xcc:0)|(rev[c]>=m-3?0xaa:0);
            if(mask)check.push_back({at,mask});
            if(a==b||b==c)edge.push_back(at);
            if(a==b&&b!=c)for(int l=0;l<2;l++)opposite.push_back({at*8+4+l,at*8+2+l});
            if(a!=b&&b==c)for(int l=0;l<2;l++)opposite.push_back({at*8+4*l+2,at*8+4*l+1});
        }
#ifdef COSET_ORDER
        // Group the 8 parity choices when the three high indices are
        // distinct. For a collision there are 2 valid choices or none.
        std::vector<int> inverse(count*8,-1);
        for(int j=0;j<f;j++)inverse[scatter[j]]=j;
        int first=-1;
        for(int j=0;j<=count;j++){
            bool full=j<count;
            if(full)for(int t=0;t<8;t++)full&=inverse[j*8+t]>=0;
            if(full){
                if(first<0)first=j;
                for(int t=0;t<8;t++)permutation.push_back(inverse[j*8+t]);
            }else{
                if(first>=0)runs.push_back({first,j});
                first=-1;
                if(j<count)for(int t=0;t<8;t++)if(inverse[j*8+t]>=0)fringe.push_back(j*8+t);
            }
        }
        for(int j:fringe)permutation.push_back(inverse[j]);
        if(permutation.size()!=size_t(f)||fringe.size()!=size_t(2*m*(m-1)))throw std::logic_error("coset count");
#endif
        const int d=m/2;
        for(int h=1;h<m;h*=2){
            auto base=[&](int t){return t+(t/h)*h;};
            levels.emplace_back();auto& blocks=levels.back();
            blocks.reserve(choose3(d+2));
            for(int i=0;i<d;i++)for(int j=i;j<d;j++)for(int k=j;k<d;k++){
                Block x{};x.i=i;x.j=j;x.k=k;
                for(int q=0;q<8;q++){
                    x.slots[q]=table(base(i)+(q>>2)*h,base(j)+((q>>1)&1)*h,base(k)+(q&1)*h);
                    for(int t=0;t<q;t++)if(x.slots[t].at==x.slots[q].at)x.skip|=1<<q;
                }
                blocks.push_back(x);
            }
        }
#ifdef SHORT_CUBE
        if(m!=64)throw std::domain_error("short cube requires dimension 64");
        std::vector<int> inverted(count,-1);
        for(size_t j=0;j<initial.size();j++)inverted[initial[j].at]=int(j);
        for(const auto& b:levels[0]){
            FirstBlock r{};
            for(int j=0;j<8;j++){
                int u=inverted[b.slots[j].at];if(u<0)continue;
                r.id[j]=u;r.mask|=1u<<j;
                if(initial[u].odd!=b.slots[j].odd)r.sign|=1u<<j;
            }
            entry.push_back(r);
        }
        for(int j=0;j<8;j++){
            alignas(64) U idx[8];
            for(int l=0;l<8;l++){
                int a=__builtin_popcount(j&l);
                idx[l]=j+8*(a&1);
                if(a&2)negturn[j]|=1<<l;
            }
            turn[j].v=_mm512_load_si512(idx);
        }
#endif
    }
    inline V load(const Row* rows,Slot s,V p4)const{
        V x=rows[s.at].v;
        if(s.r)x=_mm512_permutexvar_epi64(load_order[s.r].v,x);
        return s.odd?p4-x:x;
    }
    inline void save(Row* rows,Slot s,V x,V p4)const{
        if(s.r)x=_mm512_permutexvar_epi64(save_order[s.r].v,x);
        rows[s.at].v=s.odd?p4-x:x;
    }
#ifdef JOINT_DIAGONAL
    // (H D_x) ⊗ (H D_y) ⊗ (H D_z) = (H⊗H⊗H) D_xyz.
    // In the inverse, push the combined diagonal to the other side.
    template<bool Inverse>
    void joint_layer(Row* rows,int level,U q,U omega)const{
        const int h=1<<level;
        const U w=power(omega,m/(2*h),q);
        alignas(64) U root[132],ratio[132];root[0]=1;
        for(int j=0;j<=4*h+1;j++){
            ratio[j]=(W(root[j])<<64)/q;
            root[j+1]=W(root[j])*w%q;
        }
        alignas(64) Tw table[7][64];
        for(int k=1;k<8;k++)for(int i=0;i<2*h;i++){
            Tw& tw=table[k-1][i];
            alignas(64) U u[8],v[8];
            for(int r=0;r<8;r++){
                int id=2*i+__builtin_popcount(r&k);
                u[r]=root[id];v[r]=ratio[id];
            }
            tw.w=_mm512_load_si512(u);tw.t=_mm512_load_si512(v);tw.high=hi(tw.t);
        }
        const unsigned mask=2*h-1;
        V p=rep(q),p2=rep(2*q),p4=rep(4*q),p8=rep(8*q);
        for(auto& b:levels[level]){
            V f[8];
            #pragma GCC unroll 8
            for(int j=0;j<8;j++)f[j]=load(rows,b.slots[j],p4);
            auto diagonal=[&](){
                #pragma GCC unroll 7
                for(int j=1;j<8;j++){
                    // Each 1-D DIT block resets the twiddle at h.
                    // Do not add unreduced indices: the order of w is 4h.
                    int t=((j&4)?(b.i&(h-1)):0)+((j&2)?(b.j&(h-1)):0)+((j&1)?(b.k&(h-1)):0);
                    f[j]=table[j-1][t&mask](f[j],p);
                }
            };
            if constexpr(!Inverse){
                f[0]=trim(f[0],p2);
                diagonal();
            }
            auto mix=[](V& x,V& y,V bound){
                V a=x;x=a+y;y=a+bound-y;
            };
            // Forward ranges 2p -> 4p -> 8p -> 16p.
            // Inverse ranges 4p -> 8p -> 16p -> 8p -> 16p.
            // 16p < 2^64. A slot reflection can equal 4p exactly.
            #pragma GCC unroll 4
            for(int j=0;j<8;j+=2)mix(f[j],f[j+1],Inverse?p4:p2);
            #pragma GCC unroll 2
            for(int j=0;j<8;j+=4){
                mix(f[j],f[j+2],Inverse?p8:p4);
                mix(f[j+1],f[j+3],Inverse?p8:p4);
            }
            if constexpr(Inverse){
                #pragma GCC unroll 8
                for(int j=0;j<8;j++)f[j]=trim(f[j],p8);
            }
            #pragma GCC unroll 4
            for(int j=0;j<4;j++)mix(f[j],f[j+4],p8);
            #pragma GCC unroll 8
            for(int j=0;j<8;j++)f[j]=trim(trim(f[j],p8),p4);
            if constexpr(Inverse)diagonal();
            #pragma GCC unroll 8
            for(int j=0;j<8;j++)if(!(b.skip&(1<<j)))save(rows,b.slots[j],f[j],p4);
        }
    }
#endif
    template<bool Inverse>
    void layer(Row* rows,int level,U q,U omega)const{
#ifdef JOINT_DIAGONAL
        joint_layer<Inverse>(rows,level,q,omega);
        return;
#endif
#ifdef USE_FOLD
        if((U(1)<<60)-q<(U(1)<<24)){
            layer_impl<Inverse,Fold60>(rows,level,q,omega);
            return;
        }
#endif
        layer_impl<Inverse,Tw>(rows,level,q,omega);
    }
    template<bool Inverse,typename T>
    void layer_impl(Row* rows,int level,U q,U omega)const{
        const auto& blocks=levels[level];
        const int h=1<<level;
        alignas(64) T scale[3][32];
        U w=power(omega,m/(2*h),q),u=1;
        for(int i=0;i<m/2;i++){
            if(i%h==0)u=1;
            U v=W(u)*w%q;
            for(int a=0;a<3;a++)scale[a][i].set(u,v,a,q);
            u=W(v)*w%q;
        }
        V p=rep(q),p4=rep(4*q);
        for(const auto& b:blocks){
            V f[8];
            #pragma GCC unroll 8
            for(int j=0;j<8;j++)f[j]=load(rows,b.slots[j],p4);
            const T &x=scale[0][b.i],&y=scale[1][b.j],&z=scale[2][b.k];
            #pragma GCC unroll 4
            for(int j=0;j<8;j+=2)butterfly<Inverse>(f[j],f[j+1],z,p);
            #pragma GCC unroll 2
            for(int j=0;j<8;j+=4){butterfly<Inverse>(f[j],f[j+2],y,p);butterfly<Inverse>(f[j+1],f[j+3],y,p);}
            #pragma GCC unroll 4
            for(int j=0;j<4;j++)butterfly<Inverse>(f[j],f[j+4],x,p);
            #pragma GCC unroll 8
            for(int j=0;j<8;j++)if(!(b.skip&(1<<j)))save(rows,b.slots[j],f[j],p4);
        }
    }
    // The aligned rows are private to one worker. All non-strict triples
    // must start from zero, including the unreferenced padding at count.
    std::vector<Row>& work()const{
        thread_local std::vector<Row> a;
        a.resize(count+1);
        for(int i:edge)a[i].v=rep(0);
        a[count].v=rep(0);
        return a;
    }
#ifdef FP_AXIS
#include "axis_fma.hpp"
#endif
#ifdef SHORT_CUBE
    // Eight low-degree inputs. At this level each coefficient is
    // rotated by a power of the same fourth root across all lanes.
    void first_cube(const U* src,Row* a,U q,U omega)const{
        V p=rep(q),p2=rep(q*2),p4=rep(q*4),p8=rep(q*8);
        Tw iw;
        U w=power(omega,32,q);
        iw.set(w,w,0,q);
        for(size_t i=0;i<entry.size();i++){
            const auto& b=levels[0][i];
            const auto& k=entry[i];
            __m256i idx=_mm256_loadu_si256(reinterpret_cast<const __m256i*>(k.id));
            V x=_mm512_mask_i32gather_epi64(rep(0),k.mask,idx,src,8);
            x=_mm512_mask_sub_epi64(x,k.sign,p,x);
            V ix=trim(iw(x,p),p);
            V f[8];
            #pragma GCC unroll 8
            for(int j=0;j<8;j++){
                V u=_mm512_permutex2var_epi64(x,turn[j].v,ix);
                f[j]=_mm512_mask_sub_epi64(u,negturn[j],p,u);
            }
            auto mix=[](V& x,V& y,V bound){V a=x;x=a+y;y=a+bound-y;};
            #pragma GCC unroll 4
            for(int j=0;j<8;j+=2)mix(f[j],f[j+1],p2);
            #pragma GCC unroll 2
            for(int j=0;j<8;j+=4){mix(f[j],f[j+2],p4);mix(f[j+1],f[j+3],p4);}
            #pragma GCC unroll 4
            for(int j=0;j<4;j++)mix(f[j],f[j+4],p8);
            #pragma GCC unroll 8
            for(int j=0;j<8;j++)if(!(b.skip&(1<<j))){
                save(a,b.slots[j],trim(trim(f[j],p8),p4),p4);
            }
        }
    }
#endif
    void forward(const U* src,U q,U omega,U* dst)const{
        // The first (low bit) layer copies because the input degree is <m.
#ifdef REUSE_ROWS
        auto& a=work();
#else
        std::vector<Row> a(count);
#endif
#ifdef SHORT_CUBE
        first_cube(src,a.data(),q,omega);
        constexpr int begin=1;
#else
        for(size_t i=0;i<initial.size();i++){
            Slot s=initial[i];a[s.at].v=rep(s.odd?q-src[i]:src[i]);
        }
        constexpr int begin=0;
#endif
#ifdef FP_AXIS
        if(fp_use(q))fp_apply<false>(a.data(),q,omega);
        else
#endif
        for(int l=begin;l<int(levels.size());l++)layer<false>(a.data(),l,q,omega);
        V p=rep(q);
#ifdef COSET_ORDER
        for(const auto& bound:runs)for(int i=bound[0];i<bound[1];i++){
            _mm512_storeu_si512(dst,canonical(a[i].v,p));dst+=8;
        }
        for(int i:edge)a[i].v=canonical(a[i].v,p);
        auto v=reinterpret_cast<const U*>(a.data());
        for(int i:fringe)*dst++=v[i];
#else
        for(auto& r:a)r.v=canonical(r.v,p);
        auto v=reinterpret_cast<const U*>(a.data());
        for(int i=0;i<f;i++)dst[i]=v[scatter[i]];
#endif
    }
    static inline V last(V a,V p){
        // L=a0+a1, H=a0-a1. Replace L by L-2H. The high output H
        // contributes to the next coefficient, implementing x^m=x-2.
        for(int bit=1;bit<=4;bit*=2){
            V ix=_mm512_setr_epi64(0,1,2,3,4,5,6,7);
            V b=_mm512_permutexvar_epi64(ix^rep(bit),a);
            __mmask8 use=bit==1?0xaa:(bit==2?0xcc:0xf0);
            V h=trim(b+p-a,p);
            V l=trim(trim(b+b,p)+h,p);
            a=_mm512_mask_mov_epi64(l,use,h);
        }
        return a;
    }
    int inverse(const U* src,U q,U omega,U* dst)const{
#ifdef REUSE_ROWS
        auto& a=work();
#else
        std::vector<Row> a(count+1);
#endif
        auto v=reinterpret_cast<U*>(a.data());
#ifdef COSET_ORDER
        for(const auto& bound:runs)for(int i=bound[0];i<bound[1];i++){
            a[i].v=_mm512_loadu_si512(src);src+=8;
        }
        for(int i:fringe)v[i]=*src++;
#else
        for(int j=0;j<f;j++)v[scatter[j]]=src[j];
#endif
        for(const auto& z:opposite)v[z.dst]=q-v[z.src];
        U ri=power(omega,q-2,q);
#ifdef FP_AXIS
        if(fp_use(q))fp_apply<true>(a.data(),q,ri);
        else
#endif
        for(int l=int(levels.size())-1;l>=0;l--)layer<true>(a.data(),l,q,ri);
        V p=rep(q);
        for(int i=0;i<count;i++)a[i].v=last(canonical(a[i].v,p),p);
        // All degrees are <=2m-4. The fused terminal 2x2 map is invertible,
        // so the high-coordinate zero check is unchanged on the other axes.
        for(const auto& h:check)if(_mm512_cmpneq_epi64_mask(a[h.row].v,rep(0))&h.mask)return 4;
        U n=m*2;Mult norm(power(n*n*n,q-2,q),q);
        for(const auto& r:fold){
            U sum=0;
            for(int j=0;j<8;j++)sum+=r[j]<0?q-v[~r[j]]:v[r[j]];
            *dst++=norm(sum);
        }
        return 0;
    }
};
inline const Plan& plan(int m){
    static std::once_flag once[65];static std::unique_ptr<Plan> table[65];
    std::call_once(once[m],[m](){table[m].reset(new Plan(m));});
    return *table[m];
}
}


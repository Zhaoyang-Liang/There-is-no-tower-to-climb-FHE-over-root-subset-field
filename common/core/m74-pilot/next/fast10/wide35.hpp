// Tensor NTT, 150 = 2*3*25. One row stores the 2^3 parity channels.
// The only mixed twiddles occur between the two radix-five layers.
#pragma once
#include <array>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <stdexcept>
namespace one35 {
using V=__m512i;
using m74::rep;

using m74::trim;
constexpr int m=74,n=150,N=64824,L=75,C=L*(L+1)*(L+2)/6,F=8*C;
constexpr int count3=25*26*27/6,count5=15*16*17/6;
constexpr int idx(int i,int j,int k){
 // rank of (i,j+1,k+2) in the 77 choose 3 ordering
 return C-(77-i)*(76-i)*(75-i)/6+(j-i)*(151-i-j)/2+k-j;
}
inline int alpha(int j){return j%25+25*(j%3);}
inline int spatial(int i){int a=i%25,b=i/25;return a+25*((b+27-a)%3);}
inline int freq(int i,int bit){return (75*bit+50*(i/25)+6*(i%25/5+5*(i%5)))%150;}
struct Position {
    uint32_t at;
    uint8_t perm,save,odd,tw;
};
struct alignas(64) Row{V v;};
struct Source{int alt,mono;uint8_t parity,neg;};
struct Plan3 {
    Source input[C];
    struct Load3 {uint32_t pos;uint8_t mask;};
    Load3 initial[count3][27];
    alignas(64) Row load[64],store[64];
    uint8_t signs[8];
    std::array<Position,27> r3[count3];
    std::array<Position,125> r5[count5],last[count5];

    struct Locator {uint32_t at;uint16_t perm;uint8_t neg,mask;};
    std::vector<Locator> order;
    Row reorder[64*8];

    Position rank(int a,int b,int c){
        int x=0,y=1,z=2,odd=0;
        auto order=[&](int&i,int&j,int&r,int&s){
            if(i>j){std::swap(i,j);std::swap(r,s);odd^=1;}
        };
        order(a,b,x,y);order(b,c,y,z);order(a,b,x,y);
        int tag=x|(y<<2)|(z<<4);
        return {uint32_t(idx(a,b,c)),uint8_t(tag),uint8_t(0),uint8_t(odd),0};
    }
    template<int R> void stage(std::array<Position,R*R*R>* blocks,int kind){
        int b=0;
        for(int i=0;i<L/R;i++)for(int j=i;j<L/R;j++)for(int k=j;k<L/R;k++){
            auto group=[&](int g,int s){
                if(kind==0)return g+25*s;
                if(kind==1)return g/5*25+g%5+s*5;
                return 5*g+s;
            };
            auto&q=blocks[b++];int l=0;
            for(int u=0;u<R;u++)for(int v=0;v<R;v++)for(int w=0;w<R;w++){
                Position h=rank(group(i,u),group(j,v),group(k,w));
                h.save=(i<j||u<=v)&&(j<k||v<=w);
                if(kind==2)h.tw=(u*(i%5)+v*(j%5)+w*(k%5))%25;
                q[l++]=h;
            }
        }
    }
    Plan3(){
        for(int h=0;h<8;h++){
            int u=0;
            for(int i=0;i<8;i++)u|=(__builtin_popcount(h&i)&1)<<i;
            signs[h]=uint8_t(u);
        }
        for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++)if(x!=y&&x!=z&&y!=z){
            int t=x|(y<<2)|(z<<4);alignas(64) U a[8],b[8];
            for(int i=0;i<8;i++){
                a[i]=((i>>x)&1)|(((i>>y)&1)<<1)|(((i>>z)&1)<<2);
                b[a[i]]=i;
            }
            load[t].v=_mm512_load_si512(a);store[t].v=_mm512_load_si512(b);
        }
        Index A(m);
        for(int i=0;i<L;i++){
            assert(alpha(spatial(i))==i);
            for(int j=i;j<L;j++)for(int k=j;k<L;k++){
                int x=spatial(i),y=spatial(j),z=spatial(k),s=1,r=-1,q=-1;
                if(x<m&&y<m&&z<m&&x!=y&&x!=z&&y!=z)r=A.sorted(x,y,z,s);
                if(x<m-2&&y<m-2&&z<m-2)q=sym(A,x,y,z);
                input[idx(i,j,k)]={r,q,uint8_t((x&1)+2*(y&1)+4*(z&1)),uint8_t(s<0)};
            }
        }

        stage<3>(r3,0);
        for(int i=0;i<count3;i++)for(int j=0;j<27;j++){
            auto s=r3[i][j];auto a=input[s.at];
            U*order=(U*)&load[s.perm];
            int mask=0;
            for(int b=0;b<8;b++)mask|=(((signs[a.parity]>>order[b])&1)^int(a.neg)^int(s.odd))<<b;
            initial[i][j]={uint32_t(a.alt<0?N:a.alt),uint8_t(mask)};
        }stage<5>(r5,1);stage<5>(last,2);
        int distinct=0;
        for(auto&q:last)if(q[25].save&&q[5].save){
            distinct++;
            for(auto&x:q)assert(x.save&&x.perm==36&&!x.odd);
        }
        assert(distinct==455);

        for(int g=0;g<64;g++)for(int mask=0;mask<8;mask++){
            V idx=_mm512_setr_epi64(0,1,2,3,4,5,6,7)^rep(mask);
            reorder[g*8+mask].v=_mm512_permutexvar_epi64(idx,load[g].v);
        }
        // Natural residue order. -1 names the high entry 74 only.
        for(int i=-1;i<72;i++)for(int j=std::max(-1,i-1);j<=72;j++){
            for(int k=std::max({2,i+2,j+1})-2;k<74;k++){
                auto pos=[](int a){return alpha(a<0?74:a);};
                auto t=rank(pos(i),pos(j),pos(k));
                int parity=(i&1)+2*(j&1)+4*(k&1);
                int mask=255;
                if(i>69)mask&=0x55;
                if(j>69)mask&=0x33;
                if(k>69)mask&=0x0f;
                order.push_back({t.at,uint16_t(8*t.perm+parity),t.odd,uint8_t(mask)});
            }
        }
    }
};
inline const Plan3& tables(){static const Plan3 v;return v;}
#include "prime60.hpp"
struct Bot:Near {
    U p;
    V P,Q4;
    Fixed w3,quarter,diff,s1,ds,ss;
    std::vector<Fixed> tw;
    const Plan3& plan;
    Bot(U p,U r):Near(p),p(p),P(rep(p)),w3(power(r,50,p),p),quarter(1,p),diff(1,p),s1(1,p),ds(1,p),ss(1,p),plan(tables()){
        U z=power(r,30,p),z2=power(z,2,p),z3=power(z,3,p),z4=power(z,4,p);
        auto half=[=](U x){return (x+((x&1)?p:0))/2;};
        U a1=(4-p%4)*p,a3=(p%4)*p;
        Q4=_mm512_setr_epi64(0,a1,2*p,a3,0,a1,2*p,a3);
        diff=Fixed(half(half(sub(add(z,z4,p),add(z2,z3,p),p))),p);
        U a=half(sub(z,z4,p)),b=half(sub(z2,z3,p));
        s1=Fixed(a,p);ds=Fixed(sub(b,a,p),p);ss=Fixed(add(a,b,p),p);
        tw.reserve(25);
        for(int j=0;j<25;j++)tw.emplace_back(power(r,6*j,p),p);
    }
    inline V red(V x)const{return trim(trim(x,P+P),P);}
    inline V plus(V a,V b)const{return trim(a+b,P);}
    inline V minus(V a,V b)const{return trim(a+P-b,P);}
    inline V minus(V a)const{return trim(P-a,P);}
    template<int R,int H> inline void butterfly(V*y)const{
        V v=y[0],b=y[H],c=y[2*H];
        if constexpr(R==3){
            V d=mul(minus(b,c),w3,P);
            y[0]=red(v+b+c);
            y[H]=red(v+P-c+d);
            y[2*H]=red(v+P+P-b-d);
        }else{
            V d=y[3*H],e=y[4*H],a=b+e,h=c+d,ab=b+P-e,cd=c+P-d;
            V r=red(a+h),s=red(a+P+P-h);
            V t=v+P-_mm512_srli_epi64(r+_mm512_permutexvar_epi64(r,Q4),2),u=mul(s,diff,P);
            V k=mul(red(ab+cd),s1,P),l=mul(trim(cd,P),ds,P),g=mul(trim(ab,P),ss,P);
            V y1=t+u,y2=t+P-u,k1=plus(k,l),k2=minus(g,k);
            y[0]=plus(v,r);
            y[H]=red(y1+k1);y[2*H]=red(y2+k2);
            y[3*H]=red(y2+P-k2);y[4*H]=red(y1+P-k1);
        }
    }
// A transform at the four nonzero multiples of d is a length-five
// transform of the five hyperplane sums with normal d. Representatives
// of the 31 lines are (1,b,c), (0,1,c), and (0,0,1).
template<int D> static inline V line5(const V*x,int i){
    // Sum x[a,b] over a+D*b=i. D=5 denotes b=i.
    constexpr int n=5;
    auto get=[=](int b){
        if constexpr(D==5)return x[b*n+i];
        return x[((i+25-D*b)%5)*n+b];
    };
    return (get(0)+get(1))+(get(2)+get(3))+get(4);
}
inline V reduce10(V x)const{return red(trim(trim(x,P*8),P*4));}

template<int A,int B,int D> inline void ray(const V*x,V*y)const{
    // For a nonzero frequency only differences from plane 0 matter.
    // All the plane sums over a given direction add to the same total.
    V b=reduce10(line5<D>(x,1)),c=reduce10(line5<D>(x,2));
    V d=reduce10(line5<D>(x,3)),e=reduce10(line5<D>(x,4));
    V a=b+e,h=c+d,ab=b+P-e,cd=c+P-d;
    V r=red(a+h),s=red(a+P+P-h);
    V v;
    if constexpr(A==1&&B==0&&D==0){
        v=reduce10(line5<D>(x,0));y[0]=plus(v,r);
    }else v=minus(y[0],r);
    V t=v+P-_mm512_srli_epi64(r+_mm512_permutexvar_epi64(r,Q4),2),u=mul(s,diff,P);
    V k=mul(red(ab+cd),s1,P),l=mul(trim(cd,P),ds,P),g=mul(trim(ab,P),ss,P);
    V y1=t+u,y2=t+P-u,k1=plus(k,l),k2=minus(g,k);
    constexpr int z=D==5?1:D;
    auto save=[&](int i,V q){y[25*((i*A)%5)+5*((i*B)%5)+(i*z)%5]=red(q);};
    save(1,y1+k1);save(2,y2+k2);save(3,y2+P-k2);save(4,y1+P-k1);
}
template<int D> inline void fan(const V*x,V*y)const{
    alignas(64) V q[25];
    for(int i=0;i<5;i++){
        #pragma GCC unroll 5
        for(int z=0;z<5;z++){
            V a{};
            #pragma GCC unroll 5
            for(int j=0;j<5;j++){
                int h=D==5?5*j+i:5*((i+25-D*j)%5)+j;
                a+=x[h*5+z];
            }
            q[i*5+z]=trim(a,P*3);
        }
    }
    constexpr int a=D==5?0:1,b=D==5?1:D;
    ray<a,b,0>(q,y);ray<a,b,1>(q,y);ray<a,b,2>(q,y);
    ray<a,b,3>(q,y);ray<a,b,4>(q,y);
    if constexpr(D==5)ray<0,0,5>(q,y);
}
__attribute__((noinline)) void directions5(V*x)const{
    alignas(64) V out[125];
    fan<0>(x,out);fan<1>(x,out);fan<2>(x,out);
    fan<3>(x,out);fan<4>(x,out);fan<5>(x,out);
    for(int j=0;j<125;j++)x[j]=out[j];
}


    template<int Direction> inline void direct5(Row*rows,const std::array<Position,125>&q)const{
        alignas(64) V a[125];
        for(int k=0;k<125;k++){
            auto h=q[k];V x=rows[h.at].v;
            if constexpr(Direction==1){if(h.tw)x=mul(x,tw[h.tw],P);}
            a[k]=x;
        }
        directions5(a);
        for(int k=0;k<125;k++){
            auto h=q[k];V x=a[k];
            if constexpr(Direction==-1){if(h.tw)x=mul(x,tw[h.tw],P);}
            rows[h.at].v=x;
        }
    }

    template<int D> inline void plane3(const V*x,V*y)const{
        alignas(64) V q[9];
        #pragma GCC unroll 3
        for(int i=0;i<3;i++){
            #pragma GCC unroll 3
            for(int j=0;j<3;j++){
                auto g=[&](int b){return x[3*(D==3?3*b+i:3*((i+9-D*b)%3)+b)+j];};
                q[3*i+j]=g(0)+g(1)+g(2);
            }
        }
        #pragma GCC unroll 4
        for(int u=0;u<3+(D==3);u++){
            auto line=[&](int i){
                auto g=[&](int j){return q[u==3?j*3+i:3*((i+9-u*j)%3)+j];};
                return reduce10(g(0)+g(1)+g(2));
            };
            V b=line(1),c=line(2),v;
            if(D==0&&u==0){v=line(0);y[0]=red(v+b+c);}
            else v=red(y[0]+2*P-b-c);
            int a=u==3||D==3?0:1,h=u==3?0:(D==3?1:D),k=u==3?1:u;
            V f=mul(minus(b,c),w3,P);
            y[9*a+3*h+k]=red(v+P-c+f);
            y[9*((2*a)%3)+3*((2*h)%3)+(2*k)%3]=red(v+P+P-b-f);
        }
    }
    __attribute__((noinline)) void planes3(V*x)const{
        alignas(64) V a[27];
        plane3<0>(x,a);plane3<1>(x,a);plane3<2>(x,a);plane3<3>(x,a);
        for(int i=0;i<27;i++)x[i]=a[i];
    }
    template<bool Alt,int R,int Direction,class Blocks>
    void layer(Row*data,const Blocks&blocks)const{
        for(const auto&q:blocks){
            if constexpr(Direction!=0){
                if(q[25].save&&q[5].save){direct5<Direction>(data,q);continue;}
            }
            alignas(64) V x[R*R*R];
            for(int j=0;j<R*R*R;j++){
                auto s=q[j];V a=data[s.at].v;
                a=_mm512_permutexvar_epi64(plan.load[s.perm].v,a);
                if constexpr(Alt)if(s.odd)a=minus(a);
                if constexpr(Direction==1)if(s.tw)a=mul(a,tw[s.tw],P);
                x[j]=a;
            }
            if constexpr(R==5)directions5(x);
            else planes3(x);
            for(int j=0;j<R*R*R;j++){
                auto s=q[j];if(!s.save)continue;
                V a=x[j];
                if constexpr(Direction==-1)if(s.tw)a=mul(a,tw[s.tw],P);
                if constexpr(Alt)if(s.odd)a=minus(a);

                a=_mm512_permutexvar_epi64(plan.store[s.perm].v,a);
                if constexpr(R==3&&Alt)a=red(trim(hadamard<4>(hadamard<2>(hadamard<1>(a))),4*P));
                data[s.at].v=a;
            }
        }
    }

    void input3(const U*src,Row*rows)const{
        for(int i=0;i<count3;i++){
            auto&q=plan.r3[i];alignas(64) V x[27];
            for(int j=0;j<27;j++){
                auto a=plan.initial[i][j];
                U v=a.pos==N?0:src[a.pos];
                x[j]=_mm512_mask_blend_epi64(a.mask,rep(v),rep(neg(v,p)));
            }
            planes3(x);
            for(int j=0;j<27;j++){
                auto s=q[j];if(!s.save)continue;
                V v=x[j];if(s.odd)v=minus(v);
                rows[s.at].v=_mm512_permutexvar_epi64(plan.store[s.perm].v,v);
            }
        }
    }
    template<bool Alt> void forward(const U*src,Row*rows)const{
        if constexpr(Alt)input3(src,rows);
        else{
        for(int j=0;j<C;j++){
            auto a=plan.input[j];int pos=Alt?a.alt:a.mono;
            U v=pos<0?0:src[pos];if(Alt&&a.neg)v=neg(v,p);
            rows[j].v=_mm512_mask_blend_epi64(plan.signs[a.parity],rep(v),rep(neg(v,p)));
        }
        layer<Alt,3,0>(rows,plan.r3);
        }
        layer<Alt,5,0>(rows,plan.r5);
        layer<Alt,5,1>(rows,plan.last);
    }
    template<int H> inline V hadamard(V v)const{
        constexpr int mask=H==1?0xaa:(H==2?0xcc:0xf0);
        V w=_mm512_permutexvar_epi64(_mm512_setr_epi64(0^H,1^H,2^H,3^H,4^H,5^H,6^H,7^H),v);
        return w+_mm512_mask_sub_epi64(v,mask,P*H,v);
    }
    void inverse(Row*rows,U*out)const{
        layer<true,5,-1>(rows,plan.last);
        layer<true,5,0>(rows,plan.r5);
        layer<true,3,0>(rows,plan.r3);


        Mult normalize(power(n*n*n,p-2,p),p);
        // Fold the z, y and x indices in order. A high source at index
        // t represents t+75, so low[t]-2 high[t-1]+high[t-2] suffices.
        using V4=__m256i; using V2=__m128i;
        alignas(64) V2 B1[80]{},B2[80]{};
        alignas(64) U C1[74][80]{},C2[74][80]{};
        V4 bias=_mm256_set1_epi64x(2*p);
        V2 b8=_mm_set1_epi64x(8*p),b4=_mm_set1_epi64x(4*p);
        auto it=plan.order.begin();int t=0;
        for(int i=-1;i<72;i++){
            for(int j=std::max(-1,i-1);j<=72;j++){
                int begin=std::max({2,i+2,j+1});
                V4 hi1{},hi2{};
                for(int k=begin-2;k<74;k++){
                    auto q=*it++;
                    V h=rows[q.at].v;
                    h=_mm512_mask_sub_epi64(h,-int(q.neg),P,h);
                    h=_mm512_maskz_permutexvar_epi64(q.mask,plan.reorder[q.perm].v,h);
                    V4 z=(_mm512_castsi512_si256(h)+bias+hi2)-(hi1+hi1);
                    hi2=hi1;hi1=_mm512_extracti64x4_epi64(h,1);
                    if(k<begin)continue;
                    // 0 <= z <= 4p. The next stage is bounded by 16p.
                    V2 y=(_mm256_castsi256_si128(z)+b8+B2[k])-(B1[k]+B1[k]);
                    B2[k]=B1[k];B1[k]=_mm256_extracti128_si256(z,1);
                    if(j<std::max(1,i+1))continue;
                    y=_mm_min_epu64(y,y-b8);y=_mm_min_epu64(y,y-b4);
                    U &c=C1[j][k],&d=C2[j][k];
                    U x=U(_mm_cvtsi128_si64(y))+8*p+d-2*c;
                    d=c;c=U(_mm_extract_epi64(y,1));
                    if(i>=0)out[t++]=x;
                }
            }
        }
        assert(t==N&&it==plan.order.end());
        for(int j=0;j<N;j+=8)_mm512_storeu_si512(out+j,m74::mul(_mm512_loadu_si512(out+j),normalize,P));

    }
};
inline int expand_spectrum(const Row*rows,U p,U*dst,bool alt){
    Index I(150);int count=0;
    for(int i=0;i<L;i++)for(int j=i;j<L;j++)for(int k=j;k<L;k++){
        const U*a=(const U*)&rows[idx(i,j,k)];
        for(int s=0;s<8;s++){
            int x=freq(i,s&1),y=freq(j,s>>1&1),z=freq(k,s>>2);
            if(x==y||x==z||y==z){if(alt&&a[s])return -1; continue;}
            if(x<y&&y<z)count++;
            int sign,v=I.sorted(x,y,z,sign);
            dst[v]=alt&&sign<0?neg(a[s],p):a[s];
        }
    }
    return count;
}
}

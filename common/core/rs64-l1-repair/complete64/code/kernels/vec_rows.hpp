#pragma once
// Accumulate at most eight products in a single unsigned 128-bit word.
// 8*(4p)*(p-1) < 2^125 for p < 2^60. One Montgomery reduction then suffices
// per output and per lane. A partial final group repeats a valid input but
// masks its contributions before this sum. The API allows strided groups.
#include <cstring>
#include <chrono>
#ifdef RS_CACHE_GROUPS
#include <sys/mman.h>
#endif
namespace vec8 {
#ifdef RS_CACHE_GROUPS
struct Buffer{
    size_t size=0; Cell* data=nullptr;
    ~Buffer(){if(data)munmap(data,size);}
    Cell* acquire(size_t count){
        if(size>=count*sizeof(Cell))return data;
        if(data)munmap(data,size);
        size=((count*sizeof(Cell)+(1<<21)-1)>>21)<<21;
        void* p=mmap(nullptr,size,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);
        if(p==MAP_FAILED){size=0;data=nullptr;return nullptr;}
        madvise(p,size,MADV_HUGEPAGE);
        return data=static_cast<Cell*>(p);
    }
};
#endif
inline U correct(W t,U negInv,U p){
    W sum=t+W(U(t)*negInv)*p;
    U z=U(sum>>64);if(z>=2*p)z-=2*p;return z>=p?z-p:z;
}
template<int K>
inline void contract(const Cell &x,const Cell &a,const Cell &b,U negInv,U p,U& left,U&right){
    U u[8],v[8],w[8];
    std::memcpy(u,&x.v,sizeof u);std::memcpy(v,&a.v,sizeof v);std::memcpy(w,&b.v,sizeof w);
    W t=0,s=0;
    #pragma GCC unroll 8
    for(int k=0;k<K;k++){t+=W(u[k])*v[k];s+=W(u[k])*w[k];}
    left=add(left,correct(t,negInv,p),p);right=add(right,correct(s,negInv,p),p);
}
struct Narrow {
    std::vector<int> v;
    Narrow(int n){
        Index S(n+2);v.reserve(choose3(n));
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)v.push_back(S(i,j+1,k+2));
    }
};
inline const Narrow& squeeze(int n){
    static std::mutex mutex;static std::unique_ptr<Narrow> cache[129];
    std::lock_guard<std::mutex> g(mutex);if(!cache[n])cache[n].reset(new Narrow(n));
    return *cache[n];
}
}
extern "C" int vec_rows(int m,U p,U omega,const U *keys,const U *digits,
                          int rows,int outputs,U *state,double *timing,int mode,int stride) {
    using namespace vec8;
    if(m>64||m<4||p>=(U(1)<<60)||outputs<=0||stride<outputs||rows<=0||mode!=4)return 11;
    if(size_t(rows)*stride*choose3(m)>=1ULL<<31)return 12;
#if defined(RS_PROFILE)
    auto tick=std::chrono::steady_clock::now();
    auto tag=[&](int i){
        auto t=std::chrono::steady_clock::now();timing[i]+=std::chrono::duration<double>(t-tick).count();tick=t;
    };
#else
    auto tag=[](int){};
#endif
    const int N=choose3(m),n=m*2,F=choose3(n);Index S(n+2);
    U inv=1;for(int k=0;k<6;k++)inv*=2-p*inv;
    const auto& h=squeeze(n).v;
    // A zero digit on every requested public output contributes nothing to
    // these public product sums. No secret input enters this branch.
    std::vector<int> ids;ids.reserve(rows);
    for(int r=0;r<rows;r++){
        auto first=digits+size_t(r)*stride*N;
        if(std::any_of(first,first+size_t(outputs)*N,[](U a){return a!=0;}))ids.push_back(r);
    }
#if defined(RS_PROFILE)
    timing[7]+=rows-ids.size();
#endif
    if(ids.empty())return 0;
#ifdef RS_CACHE_GROUPS
    static thread_local Buffer buf;
    Cell* a=buf.acquire(2*S.total+F);
    if(!a)return 13;
    Cell* b=a+S.total;Cell* x=b+S.total;
#else
    std::unique_ptr<Cell[]> a(new Cell[S.total]),b(new Cell[S.total]),x(new Cell[F]);
#endif
    tag(0);
    int koff[8],doff[8];
    for(size_t start=0;start<ids.size();start+=8){
        int count=std::min<size_t>(8,ids.size()-start);
        for(int j=0;j<8;j++){
            int row=ids[start+(j<count?j:0)];
            koff[j]=row*2*N;doff[j]=row*stride*N;
        }
#ifdef RS_CACHE_GROUPS
        cache8::batch<true>(a,n,keys,0,p,omega,koff,true);
        cache8::batch<true>(b,n,keys+N,0,p,omega,koff,true);
#else
        vec8::symmetric(a.get(),S,n,keys,0,p,omega,koff,true);
        vec8::symmetric(b.get(),S,n,keys+N,0,p,omega,koff,true);
#endif
        tag(2);
        for(int o=0;o<outputs;o++){
            auto d=digits+o*N;
#ifdef RS_CACHE_GROUPS
            cache8::batch<false>(x,n,d,0,p,omega,doff);
#else
            vec8::alt(x.get(),n,d,0,p,omega,doff);
#endif
            tag(5);
            U* left=state+size_t(2*o)*F;U* right=left+F;
            if(count==8){
                for(int i=0;i<F;i++)contract<8>(x[i],a[h[i]],b[h[i]],0-inv,p,left[i],right[i]);
            }else{
                const __mmask8 mask=__mmask8((1u<<count)-1);
                for(int i=0;i<F;i++){
                    x[i].v=_mm512_maskz_mov_epi64(mask,x[i].v);
                    contract<8>(x[i],a[h[i]],b[h[i]],0-inv,p,left[i],right[i]);
                }
            }
            tag(6);
        }
    }
    return 0;
}

// Public boundary vectors, m=64. Check the quotient estimate, fused
// residual and final conversion separately from the tensor transform.
#define FC_STYLE 6
#define FC_SPLIT 1
#include "fused.cpp"
#include <cstdio>
int main(){
    U p,omega;int tested=0,primes=0;
    while(std::scanf("%lu%lu",&p,&omega)==2){
        if(!fc::ok(64,p,omega)||!fc::certified(64,p))return 2;
        auto saved=_mm_getcsr();
        _MM_SET_ROUNDING_MODE(_MM_ROUND_DOWN);
        if(fc::certified(64,p))return 3;
        _mm_setcsr(saved);
        fc::Plan f(64,p,omega);
        auto mod=_mm512_set1_pd(double(p));
        const U samples[]={0,1,2,p-1,p-2,(p-1)/2,(p+1)/2,(p-3)/2,(p+3)/2,
              p/4,p/4+1,p/4-1,p-p/4,p/3,p/3+1,omega};
        auto check=[&](U b)->bool{
            fc::DTw tw;tw.init(b,p);
            for(int64_t c:{-31,-19,-17,-8,-1,0,1,8,17,19,31}){
                int64_t h=p/2,q=p-1;
                alignas(64) int64_t x[8]={-q,-h-1,-h,-1,0,1,h,q},r[8];
                for(auto& a:x)a+=c*int64_t(p);
                auto z=tw(_mm512_cvtepi64_pd(_mm512_load_si512(x)),mod);
                auto y=_mm512_cvtpd_epi64(z);
                if(_mm512_cmp_pd_mask(z,_mm512_cvtepi64_pd(y),_CMP_NEQ_UQ))return false;
                _mm512_store_si512(r,y);
                for(int k=0;k<8;k++,tested++){
                    if(r[k]<=-int64_t(p)||r[k]>=int64_t(p))return false;
                    if((fc::I(x[k])*b-fc::I(r[k]))%p)return false;
                }
            }
            return true;
        };
        for(auto b:samples)if(!check(b))return 4;
        for(auto a:f.w){if(!check(a.w)||!check(p-a.w))return 5;}
        primes++;
    }
    std::printf("primes %d signed_integer_checks %d round_mode_guard ok\n",primes,tested);
    return primes==32?0:6;
}

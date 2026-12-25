// Included in bitlane::Plan. All inputs are public residues. Signed binary64
// integers remain exact through an entire layer of three sum/difference axes.
#if defined(__FAST_MATH__)
#error "Exact reduction requires correct rounding"
#endif
    using D=__m512d;
    struct alignas(64) DF {
        D w,r;
        inline D operator()(D x,D p)const{
            D q=_mm512_roundscale_pd(x*r,_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
            D h=_mm512_mul_pd(x,w);
            D e=_mm512_fmsub_pd(x,w,h);
            return _mm512_fnmadd_pd(q,p,h)+e;
        }
    };
    using FPTable=std::array<std::vector<DF>,6>;
    mutable std::mutex fp_lock;
    mutable std::map<std::pair<U,U>,FPTable> fp_tables;
    bool fp_use(U q)const {
        return m==64 && q>=(U(1)<<31) && q<(U(1)<<50);
    }
    const FPTable& table(U q,U omega)const{
        if(_MM_GET_ROUNDING_MODE()!=_MM_ROUND_NEAREST)throw std::domain_error("rounding mode");
        // The map is append-only. Concurrent readers retain stable addresses.
        std::lock_guard<std::mutex> guard(fp_lock);
        auto key=std::make_pair(q,omega);
        auto known=fp_tables.find(key);
        if(known!=fp_tables.end())return known->second;
        FPTable data;
        for(int l=0;l<6;l++){
            int h=1<<l;U w=power(omega,64/(2*h),q),a=1;
            double w0[132],r0[132];
            for(int i=0;i<=4*h+1;i++){
                double y=a<=q/2?double(a):-double(q-a);
                w0[i]=y;r0[i]=y/double(q);
                a=W(a)*w%q;
            }
            data[l].resize(7*2*h);
            for(int k=1;k<8;k++)for(int i=0;i<2*h;i++){
                alignas(64) double b[8],r[8];
                for(int j=0;j<8;j++){
                    int idx=2*i+__builtin_popcount(k&j);
                    b[j]=w0[idx];r[j]=r0[idx];
                }
                data[l][(k-1)*2*h+i]={_mm512_load_pd(b),_mm512_load_pd(r)};
            }
        }
        return fp_tables.emplace(key,std::move(data)).first->second;
    }
    void fp_warm(U q,U omega)const{
        if(fp_use(q)){table(q,omega);table(q,power(omega,q-2,q));}
    }
    template<bool Inverse>
    void fp_apply(Row* rows,U q,U omega)const{
        const FPTable& prep=table(q,omega);
        D p=_mm512_set1_pd(double(q)),recip=_mm512_set1_pd(1./double(q));
        for(int i=0;i<count;i++)rows[i].v=_mm512_castpd_si512(_mm512_cvtepi64_pd(rows[i].v));
#ifdef SHORT_CUBE
        constexpr int start=Inverse?0:1;
#else
        constexpr int start=0;
#endif
        for(int ll=start;ll<6;ll++){
            int l=Inverse?5-ll:ll,h=1<<l;
            const DF* root=prep[l].data();
            for(const auto& block:levels[l]){
                D f[8];
                #pragma GCC unroll 8
                for(int j=0;j<8;j++){
                    auto s=block.slots[j];
                    V v=rows[s.at].v;
                    if(s.r)v=_mm512_permutexvar_epi64(load_order[s.r].v,v);
                    D x=_mm512_castsi512_pd(v);
                    f[j]=s.odd?-x:x;
                }
                auto diagonal=[&](){
                    D quotient=_mm512_roundscale_pd(f[0]*recip,_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
                    f[0]=_mm512_fnmadd_pd(quotient,p,f[0]);
                    #pragma GCC unroll 7
                    for(int j=1;j<8;j++){
                        int t=((j&4)?(block.i&(h-1)):0)+((j&2)?(block.j&(h-1)):0)+((j&1)?(block.k&(h-1)):0);
                        f[j]=root[(j-1)*2*h+(t&(2*h-1))](f[j],p);
                    }
                };
                if constexpr(!Inverse)diagonal();
                auto mix=[](D& x,D& y){D t=x;x=t+y;y=t-y;};
                #pragma GCC unroll 4
                for(int j=0;j<8;j+=2)mix(f[j],f[j+1]);
                #pragma GCC unroll 2
                for(int j=0;j<8;j+=4){mix(f[j],f[j+2]);mix(f[j+1],f[j+3]);}
                #pragma GCC unroll 4
                for(int j=0;j<4;j++)mix(f[j],f[j+4]);
                if constexpr(Inverse)diagonal();
                #pragma GCC unroll 8
                for(int j=0;j<8;j++)if(!(block.skip&(1<<j))){
                    auto s=block.slots[j];
                    V v=_mm512_castpd_si512(s.odd?-f[j]:f[j]);
                    if(s.r)v=_mm512_permutexvar_epi64(save_order[s.r].v,v);
                    rows[s.at].v=v;
                }
            }
        }
        // Forward outputs are strictly below 8p. Inverse outputs are
        // strictly below p. Return [0,8p) for the caller's canonical().
        V add=rep(Inverse?q:8*q);
        for(int i=0;i<count;i++){
            V y=_mm512_cvtpd_epi64(_mm512_castsi512_pd(rows[i].v))+add;
            rows[i].v=Inverse?y:trim(y,add);
        }
    }

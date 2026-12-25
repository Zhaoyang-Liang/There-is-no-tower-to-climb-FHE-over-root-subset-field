// Included inside fc. The data are signed integers, represented exactly.
// See notes/30 for the binary64 range proof. No relaxed floating point.
#ifdef __FAST_MATH__
#error "The reduced products require correct rounding"
#endif
#ifndef FC_SPLIT
#error "Complex splitting required"
#endif
struct alignas(64) Dcell { __m512d v; };
using V=__m512d;
inline bool certified(int m,U p) {
    return m==64 && (U(1)<<47)<p && p<(U(1)<<48)
        && _MM_GET_ROUNDING_MODE()==_MM_ROUND_NEAREST;
}
inline V nearint(V x) {
    return _mm512_roundscale_pd(x,_MM_FROUND_TO_NEAREST_INT|_MM_FROUND_NO_EXC);
}
struct DTw {
    double b,t;
    void init(U a,U p) {
        b=a<=p/2?double(a):-double(p-a);
        t=b/double(p);
    }
    inline V operator()(V x,V p)const {
        V y=_mm512_set1_pd(b);
        V q=nearint(_mm512_mul_pd(x,_mm512_set1_pd(t)));
        V c=_mm512_mul_pd(x,y);
        V err=_mm512_fmsub_pd(x,y,c);
        V high=_mm512_fnmadd_pd(q,p,c);
        return _mm512_add_pd(high,err);
    }
};
static_assert(sizeof(DTw)==16);
// Compact public layout. Four 64-bit words of low halfwords,
// followed by two of high halfwords, for eight residues < 2^48.
inline R unpack48(const U* x) {
    R a=_mm512_cvtepu32_epi64(_mm256_loadu_si256(reinterpret_cast<const __m256i*>(x)));
    R b=_mm512_cvtepu16_epi64(_mm_loadu_si128(reinterpret_cast<const __m128i*>(x+4)));
    return a|_mm512_slli_epi64(b,32);
}
inline void pack48(U* d,R y) {
    _mm256_storeu_si256(reinterpret_cast<__m256i*>(d),_mm512_cvtepi64_epi32(y));
    _mm_storeu_si128(reinterpret_cast<__m128i*>(d+4),_mm512_cvtepi64_epi16(_mm512_srli_epi64(y,32)));
}
struct FPair {
    const SymSquare& s;
    V p;
    DTw t[128],twice[64];
#if FC_STYLE >= 8
    struct Tile {uint16_t at[16]; uint8_t im,jm;};
    std::vector<Tile> tiles;
    void build_tiles() {
        for(int h:{4,16})for(int i=0;i<32;i++)for(int j=i;j<32;j++){
            int u=i+(i/h)*3*h,v=j+(j/h)*3*h;
            Tile z;
            for(int r=0;r<4;r++)for(int c=0;c<4;c++)z.at[4*r+c]=tri2(128,u+r*h,v+c*h);
            z.im=(i%h)*(32/h);z.jm=(j%h)*(32/h);
            tiles.push_back(z);
        }
    }
    struct Quad4 {V a,b,c,d;};
    inline Quad4 had4(V a,V b,V c,V d) const{
        V e=a+b,f=a-b,g=c+d,h=c-d;
        return {e+g,f+h,e-g,f-h};
    }
    // Combined two levels. The first half of each radix-4 index
    // is the high bit of the corresponding original exponent.
    inline void radix4(Dcell* a,const Tile& z)const{
        int I=z.im,J=z.jm;
        auto load=[&](int u,int v){
            V x=a[z.at[4*u+v]].v;
            if(u==0 && v==0)return x;
            int r=(u>>1)+2*(u&1),c=(v>>1)+2*(v&1);
            return t[(r*I+c*J)&127](x,p);
        };
        auto begin=[&](int u,int v){
            return had4(load(u,v),load(u,v+1),load(u+1,v),load(u+1,v+1));
        };
        Quad4 a0=begin(0,0),b=begin(0,2),c=begin(2,0),d=begin(2,2);
        auto save=[&](int k,Quad4 o){
            a[z.at[k]].v=o.a;a[z.at[k+2]].v=o.b;a[z.at[k+8]].v=o.c;a[z.at[k+10]].v=o.d;
        };
        auto rot=[&](V x){return t[32](x,p);};
        save(0,had4(a0.a,b.a,c.a,d.a));
        save(1,had4(a0.b,rot(b.b),c.b,rot(d.b)));
        save(4,had4(a0.c,b.c,rot(c.c),rot(d.c)));
        save(5,had4(a0.d,rot(b.d),rot(c.d),_mm512_sub_pd(_mm512_setzero_pd(),d.d)));
    }
#endif
    explicit FPair(const SymSquare& a):s(a),p(_mm512_set1_pd(double(a.pl.p))){
#if FC_STYLE >= 8
        build_tiles();
#endif
        for(int i=0;i<64;i++){
            U w=s.pl.w[i].w,q=s.pl.p;
            t[i].init(w,q);
            t[i+64].init(q-w,q);
            twice[i].init(w+w>=q?w+w-q:w+w,q);
        }
    }
#if FC_STYLE >= 7
    // W is supported on [0,62)^2 prior to the 128 by 128 transform.
    // Evaluate each 2 by 2 short input polynomial at all pairs of
    // fourth roots. Three rotations suffice for its 16 outputs.
    void initial(const U* x,Dcell* a)const {
        auto get=[&](int i,int j){
            int h=s.lookup[tri2(128,i,j)];
            if(h<0)return _mm512_setzero_pd();
            if constexpr(FC_STYLE==9)return _mm512_cvtepi64_pd(unpack48(x+6*h));
            else return _mm512_cvtepi64_pd(_mm512_loadu_si512(x+8*h));
        };
        for(int i=0;i<128;i+=4)for(int j=i;j<128;j+=4){
            V e=get(i,j),b=get(i,j+2),c=get(i+2,j),d=get(i+2,j+2);
            V B=t[32](b,p),C=t[32](c,p),D=t[32](d,p);
            auto row=[&](int k,V z,V l,V r){
                Dcell* dst=a+tri(128,i+k,j);
                if(j>i || k==0)dst[0].v=z+l;
                if(j>i || k<=1)dst[1].v=z+r;
                if(j>i || k<=2)dst[2].v=z-l;
                dst[3].v=z-r;
            };
            row(0,e+c,b+d,B+D);
            row(1,e+C,b+D,B-d);
            row(2,e-c,b-d,B-D);
            row(3,e-C,b-D,B+d);
        }
    }
#endif
    void act(const U* x,Dcell* a)const {
#if FC_STYLE >= 7
        initial(x,a);
#if FC_STYLE >= 8
        for(const auto& tile:tiles)radix4(a,tile);
        constexpr int first=64,skip=5;
#else
        constexpr int first=4,skip=1;
#endif
#else
        for(const auto& f:s.start) {
            V y=f.src<0?_mm512_setzero_pd():_mm512_cvtepi64_pd(_mm512_loadu_si512(x+f.src*8));
            a[f.a].v=a[f.b].v=a[f.c].v=a[f.d].v=y;
        }
        constexpr int first=2,skip=0;
#endif
        const auto* q=s.quads.data()+2016*skip;
        const auto* z=s.same.data()+64*skip;
        // Each additional level adds at most 3p, even without reductions
        // between the six fused pairs of radix-two transforms.
        for(int h=first;h<=64;h*=2) {
            int step=64/h;
            for(int i=0;i<64;i++,z++) {
                int I=(i*step)&63;
                V a0=a[z->a].v,a1=twice[I](a[z->b].v,p),a2=t[2*I](a[z->c].v,p);
                a[z->a].v=(a0+a2)+a1;
                a[z->b].v=a0-a2;
                a[z->c].v=(a0+a2)-a1;
                for(int j=i+1;j<64;j++,q++) {
                    int J=(j*step)&63;
                    V x0=a[q->a].v,x1=t[J](a[q->b].v,p);
                    V x2=t[I](a[q->c].v,p),x3=t[I+J](a[q->d].v,p);
                    V l=x0+x1,r=x0-x1,u=x2+x3,v=x2-x3;
                    a[q->a].v=l+u;a[q->b].v=r+v;
                    a[q->c].v=l-u;a[q->d].v=r-v;
                }
            }
        }
    }
};
void contract_fp(const Plan& f,int k0,int k1,const U* W0,const U* D0,int component,int block,
                 U* out,size_t wstep,size_t dstep,int stored=-1,const U* extra=nullptr) {
    constexpr int m=64,n=128,F=n*(n-1)/2,pad=1960;
    SymSquare s(f);FPair plan(s);
    std::vector<Dcell> a(n*(n+1)/2),b(2*F);
    V p=plan.p,recip=_mm512_set1_pd(1.0/double(f.p));
    for(int r=0;r<2;r++)for(int k=k0;k<k1;k++)for(int u=0;u<m;u++) {
        // Stored primary row is at 0,1,0 in F1,F2,F3 respectively.
        // D[0] always holds the real F1 input. In F3, rotate only the
        // digit indices so the last public row can reuse D[0].
        int slot=k,channel=r;
        if constexpr(FC_STYLE==9){
            if(k1==9 && stored==0)slot=(k+1)%9;
            if(stored>=0 && !slot)channel=0;
        }
        auto d=reinterpret_cast<const DTw*>(D0+slot*dstep+(channel*m+u)*F*2);
        constexpr int words=(FC_STYLE==9?6:8);
        size_t row=((component*2+r)*(m*m/8)+block*m+u);
        const U* w=W0+k*wstep+row*words*pad;
        auto acc=b.data()+r*F;
        if(k==stored){
            auto apply=[&](const U* x,int count){
                for(int j=0;j<count;j++,x+=6,d++,acc++)
                    acc->v+=(*d)(_mm512_cvtepi64_pd(unpack48(x)),p);
            };
            apply(w,pad);
            apply(extra+row*6*(F-pad),F-pad);
        }else{
            plan.act(w,a.data());
            for(int i=0;i<n;i++){
                auto t=&a[tri(n,i,i)+1];
                for(int j=i+1;j<n;j++,t++,d++,acc++)acc->v+=(*d)(t->v,p);
            }
        }
        if((u&15)==15) {
            for(int j=r*F;j<(r+1)*F;j++){
                V x=b[j].v;
                b[j].v=_mm512_fnmadd_pd(nearint(x*recip),p,x);
            }
        }
    }
    Plane data(2*F);
    U inv2=(f.p+1)/2;
    Tw half(inv2,f.p),inv_i(W(inv2)*(f.p-f.kappa())%f.p,f.p);
    R mod=f.pv;
    for(int j=0;j<F;j++){
        R x=trim(_mm512_cvtpd_epi64(b[j].v)+mod,mod);
        R y=trim(_mm512_cvtpd_epi64(b[F+j].v)+mod,mod);
        data[j].v=half(x+y,mod);
        data[F+j].v=inv_i(x+mod-y,mod);
    }
    for(int r=0;r<2;r++)finish_plane(f,data.data()+r*F,out+((r*2+component)*m+block*8)*m*m);
}
#if FC_STYLE==9
// Offline only. The 1,953 non-padding coefficient positions contain
// canonical residues. Entry tails are zeroed, never fetched as inputs.
int compact_table(const U* x,U* y,U p,int start,int end) {
    constexpr int pad=1960,live=1953;
    R bound=rep(p);
    for(int r=start;r<end;r++){
        auto a=x+8*pad*r;
        auto b=y+6*pad*r;
        for(int j=0;j<live;j++){
            R v=_mm512_loadu_si512(a+8*j);
            if(_mm512_cmp_epu64_mask(v,bound,_MM_CMPINT_GE))return 1;
            pack48(b+6*j,v);
        }
        for(int j=6*live;j<6*pad;j++)b[j]=0;
    }
    return 0;
}
int promote_fp(const Plan& f,U* W,U* extra,int component,int block) {
    constexpr int m=64,n=128,pad=1960,F=8128;
    SymSquare s(f);FPair plan(s);
    V p=plan.p,recip=_mm512_set1_pd(1.0/double(f.p));R mod=f.pv;
    std::vector<Dcell> a(n*(n+1)/2);
    for(int r=0;r<2;r++)for(int u=0;u<m;u++){
        size_t row=(component*2+r)*(m*m/8)+block*m+u;
        U* w=W+row*6*pad;
        U* e=extra+row*6*(F-pad);
        plan.act(w,a.data());
        int k=0;
        for(int i=0;i<n;i++)for(int j=i+1;j<n;j++,k++){
            V v=a[tri(n,i,j)].v;
            V z=_mm512_fnmadd_pd(nearint(v*recip),p,v);
            R y=trim(_mm512_cvtpd_epi64(z)+mod,mod);
            if(_mm512_cmp_epu64_mask(y,mod,_MM_CMPINT_GE))return 9;
            pack48(k<pad?w+k*6:e+(k-pad)*6,y);
        }
    }
    return 0;
}
#endif

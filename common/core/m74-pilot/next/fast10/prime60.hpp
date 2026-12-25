// Product by a fixed residue modulo p = 2^k - c.
// A 30-bit split for x, and a (k-30)-bit split for the two constants.
struct Fixed:Mult {
    U a,b,h,j;
    Fixed(U w,U p):Mult(w,p) {
        const int k=64-__builtin_clzll(p);
        assert(k>=45&&k<=60&&w<p);
        U r=k-30,mask=(1ull<<r)-1;
        U t=(W(w)<<30)%p;
        a=w&mask;b=t&mask;h=w>>r;j=t>>r;
    }
};
struct Near {
    V c,bits; bool small_gap;
    explicit Near(U p){
        const int k=64-__builtin_clzll(p);
        U a=(1ull<<k)-p;
        assert(45<=k&&k<=60); small_gap=a<=(1ull<<(k-32));
        c=rep(a);bits=rep(k-30);
    }
    inline V mul(V x,const Fixed& t,V P)const{
        if(!small_gap)return m74::mul(x,t,P);
        using m74::mul32;
        V u=x&rep((1ull<<30)-1),v=_mm512_srli_epi64(x,30);
        V low=mul32(u,rep(t.a))+mul32(v,rep(t.b));
        V high=mul32(u,rep(t.h))+mul32(v,rep(t.j));
        V h=mul32(_mm512_srli_epi64(high,30),c);
        V l=_mm512_sllv_epi64(high&rep((1ull<<30)-1),bits);
        return trim(trim((low+h)+l,P+P),P);
    }
};

// Evaluate all trace moments for one output, modulo one NTT prime.
// c is monomial symmetric in (x,y,v). The Schur weight is multiplied by
// the alternant of (x,y,u). u never participates in the convolution.
#include <algorithm>
#include <array>
#include <cstdint>
#include <vector>
#include <new>
using U = uint64_t;
using Wide = __uint128_t;
using Vec = std::vector<U>;

namespace {
inline U add(U a,U b,U p) { U c=a+b; return c>=p ? c-p : c; }
inline U sub(U a,U b,U p) { return a>=b ? a-b : a+p-b; }
inline U mul(U a,U b,U p) { return Wide(a)*b%p; }
U power(U a,U e,U p) {
    U r=1;
    for (;e;e>>=1,a=mul(a,a,p)) if (e&1) r=mul(r,a,p);
    return r;
}
struct Factor {
    U w,ratio,p;
    Factor(U value,U prime): w(value),ratio((Wide(value)<<64)/prime),p(prime) {}
    U operator()(U x) const {
        U r=x*w-U((Wide(x)*ratio)>>64)*p;
        return r>=p ? r-p : r;
    }
};
struct Cube {
    int n;
    size_t size;
    U p;
    U minus_inverse;
    std::vector<Factor> forward,backward;
    Cube(int n,U p,U omega): n(n),size(size_t(n)*n*n),p(p) {
        U inverse=1;
        for (int i=0;i<6;i++) inverse*=2-p*inverse;
        minus_inverse=0-inverse;
        U a=1,b=1,inv=power(omega,p-2,p);
        for (int i=0;i<n/2;i++) {
            forward.emplace_back(a,p);
            backward.emplace_back(b,p);
            a=mul(a,omega,p);
            b=mul(b,inv,p);
        }
    }
    // Input ciphertexts carry the Montgomery factor; public weights do not.
    U product(U a,U b) const {
        Wide z=Wide(a)*b;
        U correction=U(z)*minus_inverse;
        U r=U((z+Wide(correction)*p)>>64);
        return r>=p?r-p:r;
    }
    // Forward DIF and inverse DIT meet in the same bit-reversed order.
    template<bool inverse>
    void ntt(Vec &data) const {
        const auto &roots=inverse?backward:forward;
        for (int stride=1;stride<=n*n;stride*=n) {
            for (int h=inverse?1:n/2;h>=1 && h<n;h=inverse?h*2:h/2)
                for (int j=0;j<h;j++) {
                    auto w=roots[j*(n/(2*h))];
                    for (size_t base=j*stride;base<size;base+=2*h*stride)
                        for (int t=0;t<stride;t++) {
                            size_t r=base+t,s=r+h*stride;
                            U x=data[r],y=data[s];
                            if (inverse) y=w(y);
                            data[r]=add(x,y,p);
                            U diff=sub(x,y,p);
                            data[s]=inverse?diff:w(diff);
                        }
                }
        }
        if (inverse) {
            Factor scale(power(size,p-2,p),p);
            for (auto &v:data) v=scale(v);
        }
    }
    // Degrees are at most 2m-4. Reduce X^m=X-2 independently on each axis.
    void fold(Vec &a) const {
        int m=n/2;
        for (int stride=1;stride<=n*n;stride*=n)
            for (size_t base=0;base<size;base+=n*stride)
                for (int j=0;j<(m-1)*stride;j++) {
                    size_t pos=base+j;
                    U t=a[pos+m*stride];
                    a[pos]=sub(a[pos],add(t,t,p),p);
                    a[pos+stride]=add(a[pos+stride],t,p);
                }
    }
};
struct Entry { int id,x,y,z; };
struct Ring {
    int m,L,N;
    U p;
    Cube cube;
    std::vector<std::array<int,3>> triples;
    std::vector<std::vector<Entry>> slices;
    Ring(int m,U p,U omega):m(m),L(m-3),N(m*(m-1)*(m-2)/6),p(p),
                            cube(2*m,p,omega),slices(m+2) {
        for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) for (int k=j+1;k<m;k++) {
            int id=triples.size();
            triples.push_back({i,j,k});
            for (int a=0;a<3;a++) {
                slices[k+a].push_back({id,i,j,a});
                slices[i+a].push_back({id,j,k,a});
                slices[j+a].push_back({id,k,i,a});
            }
        }
    }
    Vec input(const U* c) const {
        Vec a(cube.size);
        Factor to_montgomery((Wide(1)<<64)%p,p);
        for (int id=0;id<N;id++) {
            auto t=triples[id];
            t[1]--; t[2]-=2;
            do {
                a[(t[0]*cube.n+t[1])*cube.n+t[2]]=to_montgomery(c[id]);
            } while (std::next_permutation(t.begin(),t.end()));
        }
        cube.ntt<false>(a);
        return a;
    }
    void weight(Vec &w,int u,const U* coeff) const {
        std::fill(w.begin(),w.end(),0);
        for (auto e:slices[u]) {
            U *xy=&w[(e.x*cube.n+e.y)*cube.n],*yx=&w[(e.y*cube.n+e.x)*cube.n];
            for (int b=0;b<L;b++) {
                U v=coeff[(e.z*L+b)*N+e.id];
                xy[b]=add(xy[b],v,p);
                yx[b]=sub(yx[b],v,p);
            }
        }
        cube.ntt<false>(w);
    }
    int at(int x,int y,int u) const { return (x*m+y)*m+u; }
    // Add coefficient times t^j, for j<=2m-2, reduced modulo f(t).
    void scatter(Vec &z,int base,int step,int j,U coeff) const {
        if (j<m) {
            int ix=base+j*step;
            z[ix]=add(z[ix],coeff,p);
        } else {
            int ix=base+(j-m)*step;
            z[ix]=sub(z[ix],add(coeff,coeff,p),p);
            z[ix+step]=add(z[ix+step],coeff,p);
        }
    }
    void shift(Vec &z,int step) const {
        for (int base=0;base<int(z.size());base+=m*step)
            for (int i=base;i<base+step;i++) {
                U last=z[i+(m-1)*step];
                for (int j=m-1;j>0;j--) z[i+j*step]=z[i+(j-1)*step];
                z[i+step]=add(z[i+step],last,p);
                z[i]=sub(0,add(last,last,p),p);
            }
    }
    void finish(const Vec &product,U* out,bool scalar) const {
        const int volume=m*m*m;
        Vec dx(volume),dy(volume),du(volume),moment(volume);
        for (int x=0;x<m;x++) for (int y=0;y<m;y++) for (int u=0;u<m;u++) {
            int pos=at(x,y,u);
            for (int v=0;v<m;v++) {
                U c=product[pos*m+v];
                scatter(dx,at(0,y,u),m*m,x+v,c);
                scatter(dy,at(x,0,u),m,y+v,c);
                scatter(du,at(x,y,0),1,u+v,c);
            }
        }
        for (int b=0;b<(scalar?1:L);b++) {
            if (b) { shift(dx,m*m); shift(dy,m); shift(du,1); }
            for (int i=0;i<volume;i++) {
                const U *row=&product[i*m];
                // For 0 <= b+v <= 2m-5 only powers 0,m-1,m contribute.
                U all=mul(m-1,row[m-1-b],p);
                if (!b) all=add(all,mul(m,row[0],p),p);
                if (b) all=sub(all,mul(2*m,row[m-b],p),p);
                moment[i]=sub(sub(sub(all,dx[i],p),dy[i],p),du[i],p);
            }
            for (int a=0;a<(scalar?1:3);a++) {
                if (a) shift(moment,1);
                for (int id=0;id<N;id++) {
                    auto t=triples[id];
                    int i=t[0],j=t[1],k=t[2];
                    out[(a*L+b)*N+id]=add(add(moment[at(i,j,k)],moment[at(j,k,i)],p),
                                             moment[at(k,i,j)],p);
                }
            }
        }
    }
    void run(const U *weights,const U *inputs,int count,U *out) const {
        std::vector<Vec> prepared;
        for (int i=0;i<count*2;i++) prepared.push_back(input(inputs+i*N));
        const int volume=m*m*m;
        Vec products[2]={Vec(volume*m),Vec(volume*m)};
        Vec sums[2]={Vec(cube.size),Vec(cube.size)},w(cube.size);
        for (int u=0;u<m+2;u++) {
            for (auto &z:sums) std::fill(z.begin(),z.end(),0);
            for (int i=0;i<count;i++) {
                weight(w,u,weights+size_t(i)*3*L*N);
                for (int lane=0;lane<2;lane++) {
                    const auto &c=prepared[2*i+lane];
                    auto &s=sums[lane];
                    for (size_t j=0;j<cube.size;j++) s[j]=add(s[j],cube.product(w[j],c[j]),p);
                }
            }
            for (int lane=0;lane<2;lane++) {
                auto &s=sums[lane];
                cube.ntt<true>(s);
                cube.fold(s);
                for (int x=0;x<m;x++) for (int y=0;y<m;y++) for (int v=0;v<m;v++)
                    scatter(products[lane],at(x,y,0)*m+v,m,u,s[(x*cube.n+y)*cube.n+v]);
            }
        }
        finish(products[0],out,true);
        finish(products[1],out+N,false);
    }
};
}
extern "C" int trace_edges(int m,U p,U omega,const U *weights,const U *inputs,int count,U *out) {
    if (m<8 || m>64 || (m&(m-1)) || p<5 || p>=(U(1)<<61) || count<1 ||
        power(omega,m,p)!=p-1 || power(omega,2*m,p)!=1) return 1;
    try { Ring(m,p,omega).run(weights,inputs,count,out); }
    catch (const std::bad_alloc&) { return 2; }
    return 0;
}

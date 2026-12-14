// Convert a block of Schur moments into balanced gadget digits without an
// array of big integer moments. All primes must be < 2^61.
#include <algorithm>
#include <array>
#include <cstdint>
#include <gmp.h>
#include <vector>

namespace {
using U=uint64_t;
using Vec=std::vector<U>;
using Triple=std::array<int,3>;
struct Integers {
    std::vector<__mpz_struct> z;
    explicit Integers(int count):z(count) { for(auto& a:z) mpz_init(&a); }
    ~Integers() { for(auto& a:z) mpz_clear(&a); }
    mpz_ptr operator[](int i) { return &z[i]; }
};

struct Basis {
    int m,N;
    std::vector<Triple> triples;
    std::vector<std::array<int,6>> sparse;
    int index(int i,int j,int k) const {return (i*m+j)*m+k;}
    explicit Basis(int dim):m(dim),N(m*(m-1)*(m-2)/6) {
        std::vector<int> lookup(m*m*m,-1);
        for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++) {
            lookup[index(i,j-1,k-2)]=triples.size();
            triples.push_back({i,j,k});
        }
        // Positive permutations followed by the negative permutations of 0,1,2.
        const Triple perms[6]={{0,1,2},{1,2,0},{2,0,1},{0,2,1},{1,0,2},{2,1,0}};
        for(auto t:triples) {
            std::array<int,6> row;
            for(int a=0;a<6;a++) {
                Triple v={t[0]-perms[a][0],t[1]-perms[a][1],t[2]-perms[a][2]};
                std::sort(v.begin(),v.end());
                row[a]=(v[0]<0 || v[2]>m-3)?-1:lookup[index(v[0],v[1],v[2])];
            }
            sparse.push_back(row);
        }
    }
    // Exact synthetic division by X_j-X_i. The quotient is obtained in
    // descending j degree; the previous j plane supplies the X_i correction.
    bool divide(Vec &a,int si,int sj,int sk,U p) const {
        for(int k=0;k<m;k++) {
            for(int j=m-1;j>=0;j--) {
                for(int i=0;i<m;i++) {
                    int pos=i*si+j*sj+k*sk;
                    U value=a[pos];
                    if(i && j+1<m) {
                        value+=a[pos+sj-si];
                        if(value>=p) value-=p;
                    }
                    if(j==0 && value) return false;
                    a[pos]=value;
                }
            }
            for(int j=0;j<m;j++) for(int i=0;i<m;i++) {
                int pos=i*si+j*sj+k*sk;
                a[pos]=j+1<m?a[pos+sj]:0;
            }
        }
        return true;
    }
    bool monomial(const U* src,U* dst,Vec& buf,U p) const {
        std::fill(buf.begin(),buf.end(),0);
        for(int t=0;t<N;t++) {
            auto [x,y,z]=triples[t];
            U c=src[t],v=c?p-c:0;
            buf[index(x,y,z)]=buf[index(y,z,x)]=buf[index(z,x,y)]=c;
            buf[index(x,z,y)]=buf[index(z,y,x)]=buf[index(y,x,z)]=v;
        }
        if(!divide(buf,m*m,m,1,p) || !divide(buf,m*m,1,m,p) || !divide(buf,m,1,m*m,p))
            return false;
        for(int t=0;t<N;t++) {
            auto [x,y,z]=triples[t];
            dst[t]=buf[index(x,y-1,z-2)];
        }
        return true;
    }
    void schur(const U *src,U *dst,U p) const {
        for(int i=0;i<N;i++) {
            const auto &row=sparse[i];
            U a=0,b=0;
            for(int j=0;j<3;j++) if(row[j]>=0) a+=src[row[j]];
            for(int j=3;j<6;j++) if(row[j]>=0) b+=src[row[j]];
            U z=a+3*p-b;
            if(z>=4*p) z-=4*p;
            if(z>=2*p) z-=2*p;
            if(z>=p) z-=p;
            dst[i]=z;
        }
    }
};
}

static int convert_digits(bool wide,int m,const U *traces,int outputs,int stride,int offset,int directions,
                         const U *p,int np,const U *q,int nq,int digits,
                         const char *modulus,const char *base,const char *bound,U *out,
                         int start,int stop) {
    if(start<0 || start>=stop || stop>int64_t(outputs)*directions) return 8;
    if(m<8 || m>64 || stride<offset+directions || offset<0 || directions<1 ||
       np<1 || nq<1 || outputs<1 || digits<1) return 1;
    Basis basis(m);
    int N=basis.N;
    Integers z(13),crt(np);
    auto product=z[0],half=z[1],M=z[2],D=z[3],cap=z[4],Mh=z[5],Dh=z[6],
         temp=z[7],prime=z[8],inv=z[9],x=z[10],digit=z[11],next=z[12];
    if(mpz_set_str(M,modulus,10) || mpz_set_str(D,base,10) || mpz_set_str(cap,bound,10) ||
       mpz_cmp_ui(D,3)<0 || mpz_cmp_ui(M,2)<0) return 2;
    mpz_set_ui(product,1);
    for(int i=0;i<np;i++) mpz_mul_ui(product,product,p[i]);
    mpz_fdiv_q_2exp(half,product,1);
    if(mpz_cmp(half,cap)<0) return 3;
    mpz_fdiv_q_2exp(Mh,M,1);
    mpz_fdiv_q_2exp(Dh,D,1);
    for(int i=0;i<np;i++) {
        mpz_divexact_ui(crt[i],product,p[i]);
        mpz_set_ui(prime,p[i]);
        if(!mpz_invert(inv,crt[i],prime)) return 4;
        mpz_mul(crt[i],crt[i],inv);
    }
    Vec values(np*N),buf(m*m*m),mono(size_t(nq)*digits*N);
    // Each pair owns disjoint output rows, including every CRT limb of each digit.
    for(int item=start;item<stop;item++) {
        const int r=item/outputs,o=item%outputs;
        for(int i=0;i<np;i++) {
            const U* src=traces+((size_t(i)*outputs+o)*stride+offset+r)*N;
            if(!basis.monomial(src,&values[i*N],buf,p[i])) return 5;
        }
        for(int j=0;j<N;j++) {
            mpz_set_ui(x,0);
            for(int i=0;i<np;i++) mpz_addmul_ui(x,crt[i],values[i*N+j]);
            mpz_mod(x,x,product);
            if(mpz_cmp(x,half)>0) mpz_sub(x,x,product);
            if(mpz_cmpabs(x,cap)>0) return 6;
            mpz_add(x,x,Mh);
            mpz_mod(x,x,M);
            mpz_sub(x,x,Mh);
            for(int k=0;k<digits;k++) {
                if(wide && k+1==digits) {
                    // Exact remaining quotient; the caller accounts for a wider last digit.
                    mpz_set(digit,x);
                    mpz_set_ui(x,0);
                } else {
                    mpz_add(temp,x,Dh);
                    mpz_fdiv_qr(next,digit,temp,D);
                    mpz_sub(digit,digit,Dh);
                    mpz_swap(x,next);
                }
                for(int t=0;t<nq;t++) mono[(t*digits+k)*N+j]=mpz_fdiv_ui(digit,q[t]);
            }
            if(mpz_sgn(x)) return 7;
        }
        for(int t=0;t<nq;t++) for(int k=0;k<digits;k++) {
            U *target=out+(((size_t(t)*directions+r)*digits+k)*outputs+o)*N;
            basis.schur(&mono[(t*digits+k)*N],target,q[t]);
        }
    }
    return 0;
}

extern "C" int to_digits_block(int m,const U *traces,int outputs,int stride,int offset,int directions,
                         const U *p,int np,const U *q,int nq,int digits,
                         const char *modulus,const char *base,const char *bound,U *out,int start,int stop) {
    return convert_digits(false,m,traces,outputs,stride,offset,directions,p,np,q,nq,digits,modulus,base,
                          bound,out,start,stop);
}
extern "C" int two_wide(int m,const U *traces,int outputs,int stride,int offset,int directions,
                         const U *p,int np,const U *q,int nq,int digits,
                         const char *modulus,const char *base,const char *bound,U *out,int start,int stop) {
    if(digits!=2)return 9;
    return convert_digits(true,m,traces,outputs,stride,offset,directions,p,np,q,nq,digits,modulus,base,
                          bound,out,start,stop);
}
extern "C" int to_digits(int m,const U *traces,int outputs,int stride,int offset,int directions,
                         const U *p,int np,const U *q,int nq,int digits,
                         const char *modulus,const char *base,const char *bound,U *out) {
    if(outputs<1 || directions<1 || int64_t(outputs)*directions>INT32_MAX) return 1;
    return to_digits_block(m,traces,outputs,stride,offset,directions,p,np,q,nq,digits,modulus,base,
                           bound,out,0,directions*outputs);
}

// Reuse the same packed exterior/symmetric kernels as the original evaluator.
#include "planned_subset64.cpp"

// A product is alternating. Only strictly increasing frequency triples survive.
// Store just those values of the two public key spectra.
extern "C" int prepare_public(int m,U p,U omega,const U* rows,int count,U* spectra) {
    int n=2*m;
    Index S(n+2);
    auto rev=reversal(n);
    std::vector<U> b(S.total);
    for (int row=0;row<2*count;row++) {
        std::fill(b.begin(),b.end(),0);
        for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) for (int k=j+1;k<m;k++)
            b[sym(S,rev[k-2],rev[j-1],rev[i])]=*rows++;
        sym_transform(b,S,n,p,omega);
        for (int i=0;i<n;i++) for (int j=i+1;j<n;j++) for (int k=j+1;k<n;k++)
            *spectra++=b[S(i,j+1,k+2)];
    }
    return 0;
}

extern "C" int apply_public(int m,U p,U omega,const U* digits,const U* spectra,int count,U* out) {
    int n=2*m;
    Index A(n);
    auto rev=reversal(n);
    std::vector<U> a(A.total), z[2]={std::vector<U>(A.total),std::vector<U>(A.total)};
    for (int row=0;row<count;row++) {
        std::fill(a.begin(),a.end(),0);
        bool active=false;
        for (int i=0;i<m;i++) for (int j=i+1;j<m;j++) for (int k=j+1;k<m;k++) {
            U v=*digits++;
            if (!v) continue;
            int sign,idx=A.sorted(rev[i],rev[j],rev[k],sign);
            a[idx]=sign>0?v:neg(v,p);
            active=true;
        }
        if (!active) {
            spectra+=2*A.total;
            continue;
        }
        alt_transform(a,A,p,omega,false,true);
        for (auto &sum:z) for (int j=0;j<A.total;j++)
            sum[j]=add(sum[j],W(a[j])*(*spectra++)%p,p);
    }
    for (auto &sum:z) {
        alt_transform(sum,A,p,omega,true,false);
        if (reduce_alt(sum,out,m,p)) return 1;
        out+=choose3(m);
    }
    return 0;
}

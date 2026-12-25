// Multiply two degree-one ciphertexts pointwise, summing before the inverse NTT.
// A square needs only two symmetric transforms; Vandermonde is applied once.
#include "planned_subset64.cpp"

extern "C" int tensor_dot(int m,U p,U omega,const U *input,int terms,int mode,U *out) {
    // Mode 2 returns SC and C^2-S^2 in one pass over the same four input spectra.
    bool square=mode==1, pair=mode==2;
    if(mode<0 || mode>2 || (pair && terms!=1)) return 3;
    if (m<8 || m>64 || (m&(m-1)) || p>=(U(1)<<61) || terms<1) return 1;
    int n=2*m;
    Index A(n),S(n+2);
    auto rev=reversal(n);
    std::vector<U> roots(n,1);
    for (int j=1;j<n;j++) roots[j]=W(roots[j-1])*omega%p;
    std::vector<std::vector<U>> z(pair?6:3); std::vector<U> v[4];
    for (auto &row:z) row.resize(A.total);
    for (int i=0;i<(square?2:4);i++) v[i].resize(S.total);
    U inv=1;
    for(int k=0;k<6;k++) inv*=2-p*inv;
    Mult mont((W(1)<<64)%p,p);
    auto reduce=[=](W x)->U {
        U y=(x+W(U(x)*(0-inv))*p)>>64;
        return y>=p?y-p:y;
    };
    for(int row=0;row<terms;row++) {
        for(int f=0;f<(square?2:4);f++) {
            auto &b=v[f];
            std::fill(b.begin(),b.end(),0);
            for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++)
                b[sym(S,rev[k-2],rev[j-1],rev[i])]=*input++;
            sym_transform(b,S,n,p,omega);
        }
        int t=0;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++,t++) {
            int r=S(i,j+1,k+2);
            U a=v[0][r],b=v[1][r],c=square?a:v[2][r],d=square?b:v[3][r];
            z[0][t]=add(z[0][t],reduce(W(a)*c),p);
            z[1][t]=add(z[1][t],reduce(W(a)*d+W(b)*c),p);
            z[2][t]=add(z[2][t],reduce(W(b)*d),p);
            if(pair) {
                z[3][t]=sub(reduce(W(c)*c),reduce(W(a)*a),p);
                z[4][t]=sub(reduce(W(2)*c*d),reduce(W(2)*a*b),p);
                z[5][t]=sub(reduce(W(d)*d),reduce(W(b)*b),p);
            }
        }
    }
    int t=0;
    for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++,t++) {
        U xy=mont(sub(roots[j],roots[i],p));
        U xz=mont(sub(roots[k],roots[i],p));
        U yz=mont(sub(roots[k],roots[j],p));
        U delta=mont(reduce(W(reduce(W(xy)*xz))*yz));
        for(auto& a:z) a[t]=reduce(W(a[t])*delta);
    }
    for(auto &a:z) {
        alt_transform(a,A,p,omega,true,false);
        if(reduce_alt(a,out,m,p)) return 2;
        out+=choose3(m);
    }
    return 0;
}

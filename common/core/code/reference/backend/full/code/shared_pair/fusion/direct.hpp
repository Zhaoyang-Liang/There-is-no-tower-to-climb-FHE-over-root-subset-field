// At frequency (i,j,k) the NTT input on the shared-root triangle is precisely
// the symmetric tensor needed by the diagonal ring product. No second forward
// transform of either input lane. Convert the bit-reversed order only by lookup.
#include <mutex>
#include <atomic>
namespace exterior {
#include "planned_subset64.cpp"
}
namespace {
struct Direct {
    const Triangle &ring;
    exterior::Index E;
    int m,n;
    U p,omega;
    std::vector<int> addresses;
    explicit Direct(const Triangle &r,U root):ring(r),E(r.n),m(r.m),n(r.n),p(r.p),omega(root) {
        auto rev=exterior::reversal(n);
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++) {
            int a=rev[i],b=rev[j];
            addresses.push_back(r.index(std::min(a,b),std::max(a,b))+rev[k]);
        }
    }
    void apply(const U *coeff,const std::vector<Vec> &prepared,const int* edges,int count,int outputs,U* direct) {
        std::vector<Vec> z(2*outputs,Vec(E.total));
        Vec a(E.total);
        int last=-1;
        for(int row=0;row<count;row++) {
            auto edge=edges+4*row;
            if(edge[0]!=last) {
                last=edge[0];
                const U *src=coeff+last*ring.N;
                std::fill(a.begin(),a.end(),0);
                for(int i=0;i<m;i++) for(int j=i+1;j<m;j++) for(int k=j+1;k<m;k++)
                    a[E(i,j,k)]=*src++;
                exterior::alt_transform(a,E,p,omega,false,false);
            }
            for(int h=0;h<2;h++) {
                const auto &x=prepared[2*edge[1]+h];
                auto &s=z[2*edge[2]+h];
                for(int j=0;j<E.total;j++) {
                    U v=ring.cube.product(x[addresses[j]],a[j]);
                    s[j]=edge[3]>0?add(s[j],v,p):sub(s[j],v,p);
                }
            }
        }
        for(auto &v:z) {
            exterior::alt_transform(v,E,p,omega,true,false);
            if(exterior::reduce_alt(v,direct,m,p)) throw 1;
            direct+=ring.N;
        }
    }
};
}

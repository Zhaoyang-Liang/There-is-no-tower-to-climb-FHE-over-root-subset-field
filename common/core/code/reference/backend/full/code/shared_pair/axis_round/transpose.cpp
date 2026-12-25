// One-input expansion with a single balanced digit. Produce all output
// numerators at scale P, in the same order as the public axis labels.
#include "../fusion/window.cpp"

namespace {
struct Transpose : Window {
    using Window::Window;
    void apply(U omega,const U *coeff,const U *plain,const U *direct_input,
               const U *targets,int no,U *out) const {
        int d=3*L;
        // coeff[0:2] are both lanes of the trace key as B elements.
        // coeff[2] is the embedded constant P. plain = (0,c1),(0,c0).
        int edges[12]={0,0,0,1, 1,0,1,1, 2,1,0,1};
        Vec G(2*(d+1)*N);
        evaluate_window(coeff,plain,2,2,edges,3,0,L,G.data());
        exterior::Index A(n),S(n+2);
        auto rev=exterior::reversal(n);
        Factor mont((Wide(1)<<64)%p,p);
        std::vector<Vec> sums(2*no,Vec(A.total));
        Vec g[2]={Vec(A.total),Vec(A.total)};
        Vec ww(S.total);
        std::vector<int> extract;
        for(int i=0;i<n;i++) for(int j=i+1;j<n;j++) for(int k=j+1;k<n;k++)
            extract.push_back(S(i,j+1,k+2));
        for(int a=0;a<=d;a++){
            for(int h=0;h<2;h++){
                auto &v=g[h];
                std::fill(v.begin(),v.end(),0);
                // Window returns b-major coordinates, public weights are a-major.
                auto ptr=a==d?direct_input+h*N:G.data()+(h*(d+1)+1+3*(a%L)+a/L)*N;
                for(int j=0;j<N;j++){
                    auto [x,y,u]=triples[j];
                    int sign,i=A.sorted(rev[x],rev[y],rev[u],sign);
                    v[i]=sign>0?ptr[j]:sub(0,ptr[j],p);
                }
                exterior::alt_transform(v,A,p,omega,false,true);
            }
            for(int o=0;o<no;o++){
                auto ptr=targets+(o*(d+1)+a)*N;
                std::fill(ww.begin(),ww.end(),0);
                for(int j=0;j<N;j++){
                    auto [x,y,u]=triples[j];
                    ww[exterior::sym(S,rev[x],rev[y-1],rev[u-2])]=mont(ptr[j]);
                }
                exterior::sym_transform(ww,S,n,p,omega);
                for(int j=0;j<A.total;j++) {
                    U w=ww[extract[j]];
                    for(int h=0;h<2;h++){
                        U &v=sums[2*o+h][j];
                        v=add(v,cube.product(w,g[h][j]),p);
                    }
                }
            }
        }
        for(auto &z:sums){
            exterior::alt_transform(z,A,p,omega,true,false);
            if(exterior::reduce_alt(z,out,m,p))throw 3;
            out+=N;
        }
    }
};
}
extern "C" int expand_first(int m,U p,U omega,const U* coeff,const U* plain,
                              const U* direct_input,const U* targets,int no,U* out){
    if(m<8 || m>64 || m&(m-1) || p<5 || p>=(U(1)<<61) || power(omega,m,p)!=p-1 || no<1)return 1;
    try {Transpose(m,p,omega).apply(omega,coeff,plain,direct_input,targets,no,out);}
    catch(...){return 2;}
    return 0;
}

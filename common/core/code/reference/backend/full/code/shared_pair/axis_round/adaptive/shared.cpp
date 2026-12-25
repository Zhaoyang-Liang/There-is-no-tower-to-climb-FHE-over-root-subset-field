// Shared-root trace and switch share the inverse of the diagonal contribution.
// The full-window schedule is used only when the memory planner admits it.
#include "../stream.cpp"
extern "C" int spectra(int m,U p,U omega,const U* weights,int nw,U* out) {
    if(m<8 || m>64 || (m&(m-1)) || nw<=0 || p<5 || p>=(U(1)<<61))return 1;
    try{
        Stream a(m,p,omega);
        Vec w(a.size);
        for(int t=m-1;t>=2;t--)for(int j=0;j<nw;j++){
            a.transform_weight(w,t,weights+size_t(j)*3*a.L*a.N);
            std::copy(w.begin(),w.end(),out);
            out+=a.size;
        }
    }catch(...){return 2;}
    return 0;
}
extern "C" int joint_layer(int m,U p,U omega,const U* weights,int nw,int cached,
        const U* c,int ni,int no,const int* edges,int ne,U* traces,
        const U* diag,int nd,const int* maps,int nm,U factor,U* dest,int merge,int has_trace) {
    if(m<8 || m>64 || (m&(m-1)) || nw<=0 || ni<1 || no<1 || p<5 ||
       p>=(U(1)<<61) || !ne || factor>=p || power(omega,m,p)!=p-1)return 1;
    for(int k=0;k<=1;k++)for(int j=0;j<(k?nm:ne);j++){
        auto row=(k?maps:edges)+4*j;
        if(row[0]<0 || row[0]>=(k?nd:nw) || row[1]<0 || row[1]>=ni || row[2]<0 ||
            row[2]>=no || (row[3]!=1 && row[3]!=-1))return 2;
    }
    try{
        Stream a(m,p,omega);
        int N=a.N,L=a.L;
        std::vector<Vec> x;
        x.reserve(2*ni);
        for(int i=0;i<2*ni;i++)x.push_back(a.packed_input(c+i*N));
        if(nm && !merge) Direct(a,omega).apply(diag,x,maps,nm,no,dest);
        if(nm && merge) {
            Direct D(a,omega);
            Vec y(D.E.total);
            int prev=-1;
            Factor mult(factor,p);
            for(int j=0;j<nm;j++){
                auto e=maps+4*j;
                if(prev!=e[0]){
                    prev=e[0];
                    const U* src=diag+size_t(prev)*N;
                    std::fill(y.begin(),y.end(),0);
                    for(int i=0;i<m;i++)for(int u=i+1;u<m;u++)for(int v=u+1;v<m;v++)
                        y[D.E(i,u,v)]=mult(*src++);
                    exterior::alt_transform(y,D.E,p,omega,false,false);
                }
                for(int h=0;h<2;h++){
                    auto &in=x[2*e[1]+h];
                    U* s=dest+size_t(2*e[2]+h)*D.E.total;
                    for(int i=0;i<D.E.total;i++) {
                        U b=a.cube.product(in[D.addresses[i]],y[i]);
                        s[i]=e[3]>0?add(s[i],b,p):sub(s[i],b,p);
                    }
                }
            }
        }
        if(!has_trace)return 0;
        std::vector<Moments> z;
        std::vector<Recover> rec;
        z.reserve(2*no);rec.reserve(2*no);
        for(int o=0;o<no;o++){
            z.emplace_back(a,0,1,true,traces,a.oriented);
            z.emplace_back(a,0,L,false,traces+N,a.oriented);
            traces+=(1+3*L)*N;
            rec.emplace_back(a);rec.emplace_back(a);
        }
        Vec w(a.size);
        std::vector<Vec> sums(2*no,Vec(a.size));
        for(int t=m-1;t>=2;t--){
            for(auto &s:sums)std::fill(s.begin(),s.end(),0);
            int last=-1;
            for(int j=0;j<ne;j++) {
                auto e=edges+4*j;
                if(!cached && last!=e[0]){
                    last=e[0];a.transform_weight(w,t,weights+size_t(last)*3*L*N);
                }
                const U *wt=cached?weights+(size_t(m-1-t)*nw+e[0])*a.size:w.data();
                for(int h=0;h<2;h++){
                    auto &s=sums[2*e[2]+h];
                    const auto &in=x[2*e[1]+h];
                    for(size_t k=0;k<a.size;k++){
                        U b=a.cube.product(wt[k],in[k]);
                        s[k]=e[3]>0?add(s[k],b,p):sub(s[k],b,p);
                    }
                }
            }
            for(int j=0;j<2*no;j++){
                if(t<m-1)rec[j].advance();
                a.collect_rows(sums[j],[&](int i,int u,const U* row){
                    z[j].add_row(i,u,t,row);rec[j].inject(i,u,row);
                });
            }
        }
        for(int j=0;j<2*no;j++) {
            rec[j].finish(z[j]);z[j].correct();
        }
    }catch(...){return 3;}
    return 0;
}

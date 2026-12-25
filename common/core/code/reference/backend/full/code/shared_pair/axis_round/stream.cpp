// One convolution pass. Reuse private, disposable public-weight residues for
// the unprojected tails of the second ciphertext component. No file edits.
#include "../fusion/window.cpp"

namespace {
struct Stream:Window {
    const int pairs;
    std::vector<int> oriented;
    Stream(int m,U p,U w):Window(m,p,w),pairs(m*(m-1)/2),oriented(m*m*m) {
        for(int id=0;id<N;id++) for(int j=0;j<3;j++) {
            auto t=triples[id];
            int x=t[j],y=t[(j+1)%3],u=t[(j+2)%3];
            oriented[at(x,y,u)]=id+1;
            oriented[at(y,x,u)]=-id-1;
        }
    }
    int rank(int x,int y)const{return x*(2*m-x-1)/2+y-x-1;}
    // At each b, the three Schur columns and (t,x<y) both have size 3N.
    size_t pos(int slot,int b)const{return size_t((slot/N)*L+b)*N+slot%N;}
    size_t tail_pos(int slot,int b,int skip)const{
        return size_t((slot/N)*(L-skip)+b-skip)*N+slot%N;
    }
    size_t extra()const{return 2*m*m*m+2*pairs*L;}
    void convert(U* coeff)const {
        Vec tmp(3*N);
        for(int b=0;b<L;b++){
            std::fill(tmp.begin(),tmp.end(),0);
            for(int t=2;t<m;t++) for(auto e:slices[t]) {
                int x=std::min(e.x,e.y),y=std::max(e.x,e.y);
                U &r=tmp[(t-2)*pairs+rank(x,y)];
                U c=coeff[(e.z*L+b)*N+e.id];
                r=e.x<e.y?add(r,c,p):sub(r,c,p);
            }
            for(int a=0;a<3;a++)std::copy_n(tmp.data()+a*N,N,coeff+(a*L+b)*N);
        }
    }
    void packed(Vec &w,int t,const U* c)const {
        std::fill(w.begin(),w.end(),0);
        for(int x=0;x<m;x++) for(int y=x+1;y<m;y++){
            U* dst=w.data()+index(x,y);
            int slot=(t-2)*pairs+rank(x,y);
            for(int b=0;b<L;b++)dst[b]=c[pos(slot,b)];
            line<false>(dst);
        }
        exterior<false>(w);
    }
    // F_0,F_1 arrive last and need only two extra x<y by L planes.
    void keep(U* store,U* extra0,int t,int x,int y,int width,const U* row)const {
        int j=rank(x,y);
        int slot=(t-2)*pairs+j;
        for(int b=width;b<L;b++){
            U a=sub(mul(m-1,row[m-1-b],p),mul(2*m,row[m-b],p),p);
            if(t<2)extra0[(t*pairs+j)*L+b]=a;
            else store[pos(slot,b)]=a;
        }
    }
    void forward(U* weights,const U* inputs,int ni,int no,const int* edges,int ne,
                 int width,U* out,U* aux,U omega,const U* diag,const int* map,int nd,U* direct)const {
        const int D=3*L*N,vol=m*m*m;
        std::vector<Vec> prepared;
        for(int i=0;i<2*ni;i++)prepared.emplace_back(packed_input(inputs+i*N));
        if(nd)Direct(*this,omega).apply(diag,prepared,map,nd,no,direct);
        std::vector<Moments> z;
        std::vector<Recover> a;
        a.reserve(2*no);z.reserve(2*no);
        for(int o=0;o<no;o++) {
            convert(weights+size_t(o)*D);
            z.emplace_back(*this,0,1,true,out,oriented);
            z.emplace_back(*this,0,width,false,out+N,oriented);
            out+=(1+3*width)*N;
            a.emplace_back(*this);a.emplace_back(*this);
        }
        Vec w(size);
        std::vector<Vec> sums(2*no,Vec(size));
        for(int t=m-1;t>=2;t--) {
            for(auto &v:sums)std::fill(v.begin(),v.end(),0);
            int last=-1;
            for(int j=0;j<ne;j++) {
                auto e=edges+4*j;
                if(e[0]!=last){
                    last=e[0];
                    U* c=weights+size_t(last)*D;
                    if(last<no)packed(w,t,c);else transform_weight(w,t,c);
                }
                for(int h=0;h<2;h++){
                    U* acc=sums[2*e[2]+h].data();
                    const U* c=prepared[2*e[1]+h].data();
                    if(e[3]>0)for(size_t i=0;i<size;i++)acc[i]=add(acc[i],cube.product(w[i],c[i]),p);
                    else for(size_t i=0;i<size;i++)acc[i]=sub(acc[i],cube.product(w[i],c[i]),p);
                }
            }
            // All uses of this weight slice have finished before the first write.
            for(int j=0;j<2*no;j++) {
                if(t<m-1)a[j].advance();
                collect_rows(sums[j],[&](int x,int y,const U* row){
                    z[j].add_row(x,y,t,row);
                    a[j].inject(x,y,row);
                    if(j&1)keep(weights+size_t(j/2)*D,aux+extra()*(j/2),t,x,y,width,row);
                });
            }
        }
        for(int j=0;j<2*no;j++){
            auto &rec=a[j];
            rec.finish(z[j]);
            if(j&1) {
                U* store=weights+size_t(j/2)*D;
                U* tail=aux+extra()*(j/2);
                for(int x=0;x<m;x++) for(int y=x+1;y<m;y++){
                    keep(store,tail,0,x,y,width,rec.prev.data()+at(x,y,0));
                    keep(store,tail,1,x,y,width,rec.tail.data()+at(x,y,0));
                }
                std::copy_n(z[j].dx.data(),vol,tail+2*pairs*L);
                std::copy_n(z[j].du.data(),vol,tail+2*pairs*L+vol);
            }
            z[j].correct();
        }
    }
    void next(const U* bank,const U* aux,int no,int first,int width,U* out,int skip=0)const {
        const int vol=m*m*m;
        for(int o=0;o<no;o++){
            Moments z(*this,first,width,false,out,oriented);
            std::copy_n(aux+2*pairs*L,vol,z.dx.data());
            std::copy_n(aux+2*pairs*L+vol,vol,z.du.data());
            for(int b=first;b<first+width;b++) {
                auto dot=[&](int x,int y,int u,int a)->U {
                    bool flip=x>y;
                    int j=flip?rank(y,x):rank(x,y);
                    auto value=[&](int t)->U{
                        return t<2?aux[(t*pairs+j)*L+b]:bank[tail_pos((t-2)*pairs+j,b,skip)];
                    };
                    U s=0;
                    if(u>=a)s=value(u-a);
                    else {U v=value(m+u-a);s=sub(0,add(v,v,p),p);}
                    if(u && u<=a)s=add(s,value(m+u-a-1),p);
                    return flip?sub(0,s,p):s;
                };
                for(int id=0;id<N;id++){
                    auto [x,y,u]=triples[id];
                    for(int a=0;a<3;a++)
                        out[((b-first)*3+a)*N+id]=add(add(dot(x,y,u,a),dot(y,u,x,a),p),dot(u,x,y,a),p);
                }
            }
            z.correct();
            bank+=3*(L-skip)*N;aux+=extra();out+=3*width*N;
        }
    }
};
}
extern "C" int run_bank(int m,U p,U omega,U* weights,int nw,const U* inputs,int ni,int no,
        const int* edges,int ne,int first,int width,U* out,U* aux,
        const U* diag,int nd,const int* map,int count,U* direct){
    if(m<8 || m>64 || m&(m-1) || p<5 || p>=(U(1)<<61) || power(omega,m,p)!=p-1 ||
       no<1 || nw<no || ni<1 || first<0 || width<1 || width+first>m-3 || ne<1) return 1;
    for(int k=0;k<=1;k++)for(int i=0;i<(k?count:ne);i++){
        auto row=(k?map:edges)+4*i;
        if(row[0]<0 || row[0]>=(k?nd:nw) || row[1]<0 || row[1]>=ni || row[2]<0 ||
           row[2]>=no || (row[3]!=1 && row[3]!=-1))return 2;
    }
    try {
        Stream z(m,p,omega);
        if(first)z.next(weights,aux,no,first,width,out);
        else z.forward(weights,inputs,ni,no,edges,ne,width,out,aux,omega,diag,map,count,direct);
    }catch(...){return 3;}
    return 0;
}

// Only the unread b columns survive a CRT-prime batch. No access to weights or inputs.
extern "C" int read_tail(int m,U p,U omega,const U* tail,const U* aux,
                         int no,int skip,int first,int width,U* out) {
    if(m<8 || m>64 || (m&(m-1)) || p<5 || p>=(U(1)<<61) || power(omega,m,p)!=p-1 ||
       no<1 || skip<1 || first<skip || width<1 || first+width>m-3) return 1;
    try {Stream z(m,p,omega); z.next(tail,aux,no,first,width,out,skip);}
    catch(...) {return 3;}
    return 0;
}

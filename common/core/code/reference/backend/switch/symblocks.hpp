// Symmetric analogue of the exterior transform. Coordinates are tensor
// values (not sums over permutations), so repeated pairs need binomial terms.
namespace symlayer {
struct Plan {
    struct Stage {
        int h;
        std::vector<std::array<int,8>> tri;
        std::vector<std::array<int,6>> dbl;
        std::vector<std::array<int,4>> sng;
        Stage(const Index& S,int m,int h):h(h){
            auto x=[&](int i){return i+i/h*h;};
            tri.reserve(choose3(m));dbl.reserve(m*(m-1));sng.reserve(m);
            for(int i=0;i<m;i++) {
                int a=x(i),b=a+h;
                sng.push_back({sym(S,a,a,a),sym(S,a,a,b),sym(S,a,b,b),sym(S,b,b,b)});
                for(int j=0;j<m;j++)if(i!=j){
                    int c=x(j);
                    dbl.push_back({sym(S,a,a,c),sym(S,a,b,c),sym(S,b,b,c),
                                   sym(S,a,a,c+h),sym(S,a,b,c+h),sym(S,b,b,c+h)});
                    if(i<j)for(int k=j+1;k<m;k++){
                        std::array<int,8> r;
                        for(int t=0;t<8;t++)r[t]=sym(S,a+h*(t>>2),c+h*((t>>1)&1),x(k)+h*(t&1));
                        tri.push_back(r);
                    }
                }
            }
        }
    };
    std::vector<Stage> stages;
    Plan(int n){Index S(n+2);for(int h=1;h<n;h*=2)stages.emplace_back(S,n/2,h);}
};
static const Plan& plan(int n){
    static std::mutex lock;
    static std::unique_ptr<Plan> plans[129];
    std::lock_guard<std::mutex> g(lock);
    if(!plans[n])plans[n].reset(new Plan(n));
    return *plans[n];
}
inline U canonical(U x,U p){
    if(x>=4*p)x-=4*p;
    if(x>=2*p)x-=2*p;
    return x>=p?x-p:x;
}
inline void pair3(U& x,U& y,U& z,Mult w,Mult w2,U p){
    U a=canonical(x,p),b=w(canonical(y,p)),c=w2(canonical(z,p));
    U t=add(b,b,p),s=add(a,c,p);
    x=add(s,t,p);y=sub(a,c,p);z=sub(s,t,p);
}
static void transform(std::vector<U>& a,int n,U p,U omega){
    const auto& stages=plan(n).stages;
    for(auto &v:stages[0].tri)for(int id:v)a[id]=a[v[0]];
    for(auto &v:stages[0].dbl)for(int id:v)a[id]=a[v[0]];
    for(auto &v:stages[0].sng)for(int id:v)a[id]=a[v[0]];
    int m=n/2;
    for(size_t t=1;t<stages.size();t++){
        const auto& s=stages[t];U step=power(omega,m/s.h,p),u=1;
        std::vector<Mult> w;w.reserve(m);
        for(int i=0;i<m;i++){
            if(i%s.h==0)u=1;
            w.emplace_back(u,p);u=W(u)*step%p;
        }
        auto ptr=s.tri.data();
        auto db=s.dbl.data();
        for(int i=0;i<m;i++){
            U v=w[i].w;Mult w2(W(v)*v%p,p),w3(W(w2.w)*v%p,p);
            auto row=s.sng[i];
            U x=canonical(a[row[0]],p),y=w[i](canonical(a[row[1]],p)),z=w2(canonical(a[row[2]],p)),r=w3(canonical(a[row[3]],p));
            U y3=add(add(y,y,p),y,p),z3=add(add(z,z,p),z,p);
            a[row[0]]=add(add(x,y3,p),add(z3,r,p),p);
            a[row[1]]=sub(add(x,y,p),add(z,r,p),p);
            a[row[2]]=add(sub(sub(x,y,p),z,p),r,p);
            a[row[3]]=sub(add(sub(x,y3,p),z3,p),r,p);
            for(int j=0;j<m;j++)if(j!=i){
                U q[6];for(int h=0;h<6;h++)q[h]=a[(*db)[h]];
                pair3(q[0],q[1],q[2],w[i],w2,p);pair3(q[3],q[4],q[5],w[i],w2,p);
                for(int h=0;h<3;h++)wedge::fly(q[h],q[h+3],w[j],p+p);
                for(int h=0;h<6;h++)a[(*db)[h]]=q[h];
                ++db;
                if(i<j)for(int k=j+1;k<m;k++,ptr++){
                    U b[8];for(int l=0;l<8;l++)b[l]=a[(*ptr)[l]];
                    for(int l=0;l<8;l+=2)wedge::fly(b[l],b[l+1],w[k],p+p);
                    for(int l=0;l<8;l+=4){wedge::fly(b[l],b[l+2],w[j],p+p);wedge::fly(b[l+1],b[l+3],w[j],p+p);}
                    for(int l=0;l<4;l++)wedge::fly(b[l],b[l+4],w[i],p+p);
                    for(int l=0;l<8;l++)a[(*ptr)[l]]=b[l];
                }
            }
        }
    }
    for(auto& z:a)z=canonical(z,p);
}
}

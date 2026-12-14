// Trace: exterior square in the first two variables, ordinary third coordinate.
// Forward DIF, inverse DIT. mode=1 retains the early fold; mode=2 fuses all axes.
struct Triangle122: Stream {
    using Stream::Stream;
    template<bool inv>
    inline void fly122(U &x,U &y,const Factor &w) const {
        U a=x,b=inv?w(y):y;
        x=add(a,b,p);U z=sub(a,b,p);
        y=inv?z:w(z);
    }
    template<bool inv>
    inline void cross(U& a,U& b,U& c,U& d,const Factor &w,const Factor &v) const {
        fly122<inv>(a,b,v);fly122<inv>(c,d,v);
        fly122<inv>(a,c,w);fly122<inv>(b,d,w);
    }
    template<bool inv,bool all>
    void blocks(Vec& f) const {
        const auto &r=inv?cube.backward:cube.forward;
        for(int h=inv?1:m;h>0&&h<n;h=inv?2*h:h/2){
            auto low=[h](int i){return i+(i/h)*h;};
            int stride=m/h;
            for(int i=0;i<m;i++){
                int x=low(i);
                const auto &u=r[(i%h)*stride];
                U *diag=f.data()+index(x,x+h);
                Factor det(sub(0,add(u.w,u.w,p),p),p);
                if(all){
                    for(int k=0;k<m;k++){
                        int t=low(k);
                        fly122<inv>(diag[t],diag[t+h],r[(k%h)*stride]);
                    }
                }
                for(int t=0;t<n;t++)diag[t]=det(diag[t]);
                for(int j=i+1;j<m;j++){
                    int y=low(j);bool flip=x+h>y;
                    const auto &v=r[(j%h)*stride];
                    U *a=f.data()+index(x,y),*b=f.data()+index(x,y+h);
                    U *c=f.data()+index(std::min(x+h,y),std::max(x+h,y));
                    U *d=f.data()+index(x+h,y+h);
                    if(all){
                        for(int k=0;k<m;k++){
                            int t=low(k);
                            auto &wk=r[(k%h)*stride];
                            U s[8]={a[t],b[t],c[t],d[t],a[t+h],b[t+h],c[t+h],d[t+h]};
                            if(flip){s[2]=sub(0,s[2],p);s[6]=sub(0,s[6],p);}
                            for(int e=0;e<8;e+=4)cross<inv>(s[e],s[e+1],s[e+2],s[e+3],u,v);
                            for(int e=0;e<4;e++)fly122<inv>(s[e],s[e+4],wk);
                            if(flip){s[2]=sub(0,s[2],p);s[6]=sub(0,s[6],p);}
                            a[t]=s[0];b[t]=s[1];c[t]=s[2];d[t]=s[3];
                            a[t+h]=s[4];b[t+h]=s[5];c[t+h]=s[6];d[t+h]=s[7];
                        }
                    }else for(int t=0;t<n;t++){
                        U q=flip?sub(0,c[t],p):c[t];
                        cross<inv>(a[t],b[t],q,d[t],u,v);
                        c[t]=flip?sub(0,q,p):q;
                    }
                }
            }
        }
    }

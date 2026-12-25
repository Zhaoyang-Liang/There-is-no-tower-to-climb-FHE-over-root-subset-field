// Length 150 over the native primes. All products use the existing
// Shoup operator on canonical residues. No numerical approximation.
struct Fast150:Plan{
  std::vector<Mult> phase;
  Mult w,quarter,diff,s1,ds,ss;
  Fast150(int len,U v,U p):Plan(len,v,p),w(power(v,25,p),p),
   quarter(1,p),diff(1,p),s1(1,p),ds(1,p),ss(1,p){
    assert(len==150 && p<(1ull<<60));
    U z=power(v,30,p),z2=power(z,2,p),z3=power(z,3,p),z4=power(z,4,p);
    auto half=[&](U x){return (x+((x&1)?p:0))/2;};
    quarter=Mult(half(half(1)),p);
    diff=Mult(half(half(sub(add(z,z4,p),add(z2,z3,p),p))),p);
    U a=half(sub(z,z4,p)),b=half(sub(z2,z3,p));
    s1=Mult(a,p);ds=Mult(sub(b,a,p),p);ss=Mult(add(a,b,p),p);
    for(int j=0;j<30;j++)for(int i=1;i<5;i++)phase.emplace_back(power(v,j*i,p),p);
  }
  static inline V plus(V a,V b,V p){return trim(a+b,p);}
  static inline V minus(V a,V b,V p){return trim(a+p-b,p);}
  static inline V reduce4(V a,V p){return trim(trim(a,p+p),p);}
  template<int H> inline void five(V*y,int j,V p)const{
    V v=y[0],b=y[H],c=y[2*H],d=y[3*H],e=y[4*H];
    if(j){
       auto row=phase.data()+4*j;
       b=mul(b,row[0],p);c=mul(c,row[1],p);
       d=mul(d,row[2],p);e=mul(e,row[3],p);
    }
    V a=b+e,h=c+d,ab=b+p-e,cd=c+p-d;
    V r=reduce4(a+h,p),s=reduce4(a+p+p-h,p);
    V t=v+p-mul(r,quarter,p),u=mul(s,diff,p);
    V k=mul(reduce4(ab+cd,p),s1,p),l=mul(trim(cd,p),ds,p),g=mul(trim(ab,p),ss,p);
    V y1=t+u,y2=t+p-u,k1=plus(k,l,p),k2=minus(g,k,p);
    y[0]=plus(v,r,p);
    y[H]=reduce4(y1+k1,p);y[2*H]=reduce4(y2+k2,p);
    y[3*H]=reduce4(y2+p-k2,p);y[4*H]=reduce4(y1+p-k1,p);
  }
  template<bool Short> inline void runline(V*x,V*y)const{
    V p=rep(this->p);
    for(int j=0;j<5;j++)for(int i=0;i<5;i++){
       int b=j+5*i;V*o=y+30*j+6*i;
       V a=x[b],u=x[b+25],v=x[b+50],ca=a,cu=u,cv=v;
       if constexpr(!Short){
          V a1=x[b+75],u1=x[b+100],v1=x[b+125];
          ca=minus(a,a1,p);cu=minus(u,u1,p);cv=minus(v,v1,p);
          a=plus(a,a1,p);u=plus(u,u1,p);v=plus(v,v1,p);
       }
       V c=mul(plus(cu,cv,p),w,p),d=mul(minus(u,v,p),w,p);
       o[0]=reduce4(a+u+v,p);o[1]=reduce4(ca+p-cv+c,p);o[2]=reduce4(a+p-u+d,p);
       o[3]=reduce4(ca+p-cu+cv,p);o[4]=reduce4(a+p+p-v-d,p);o[5]=reduce4(ca+p+cu-c,p);
    }
    for(int b=0;b<150;b+=30)for(int j=0;j<6;j++)five<6>(y+b+j,j*5,p);
    for(int j=0;j<30;j++)five<30>(y+j,j,p);
  }
};
inline void short_line(const Fast150&T,V*x,V*y){T.runline<true>(x,y);}
inline void full_line(const Fast150&T,V*x,V*y){T.runline<false>(x,y);}

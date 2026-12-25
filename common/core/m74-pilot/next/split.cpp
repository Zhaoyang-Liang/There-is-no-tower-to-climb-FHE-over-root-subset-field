// Direct RNS conversion to balanced digits. The digit count is one or two.
// The unfused integer path remains available at every ambiguous boundary.
#include "quotient.cpp"
namespace qt {
struct Sums {I a,b,c;};
struct Whole {U lo,hi,carry;};
struct Scalar {U mont,blo,bhi,clo,chi;};
inline W fixed(U x,U hi,U lo){
    return (W(x)*hi+U((W(x)*lo)>>64))>>6;
}
template<int D>
int split(int count,int total,int lanes,int threads,const U*ps,const U*ys,
        const Scalar*fac,const U*drivers,const U*src,U residue,U margin,U*dst) {
    if(count<1||count>16||total<count||total>32||lanes<1||lanes>8||
       threads<1||threads>48||residue>=one||margin>=U(half))return 2;
    Field a[16],b[32];
    U s=0;
    for(int j=0;j<count;j++){
       if(ps[j]<257||ps[j]>=(U(1)<<60)||!(ps[j]&1))return 2;
       a[j].init(ps[j]);s+=ps[j];
    }
    if(s>=(U(1)<<62)-128)return 2;
    for(int j=0;j<total;j++){
       if(ys[j]<257||ys[j]>=(U(1)<<60)||!(ys[j]&1))return 2;
       b[j].init(ys[j]);
    }
    const int length=lanes*N,cols=count+4,ranges=(length+chunk-1)/chunk;
    const Basis &base=matrix();
    auto sum=new Sums[length];
    auto zbuf=new Sums[lanes*(N+1)];
    for(int j=0;j<lanes;j++)zbuf[j*(N+1)+N]={};
    auto w=new Whole[length];
    auto alpha=new U[count*length];
    unsigned ambiguous=0;
    #pragma omp parallel num_threads(threads) reduction(|:ambiguous)
    {
        #pragma omp for schedule(static)
        for(int t=0;t<ranges;t++){
            int to=std::min((t+1)*chunk,length);
            for(int k=t*chunk;k<to;k++){
                I x=0;W r=0,h=0;
                for(int j=0;j<count;j++){
                    auto f=fac[j];
                    U g=a[j].red(W(src[j*length+k])*f.mont);
                    alpha[j*length+k]=g;x+=a[j].frac(g);
                    r+=fixed(g,f.bhi,f.blo);
                    if constexpr(D==2)h+=fixed(g,f.chi,f.clo);
                }
                sum[k]={x,I(r&(one-1)),I(h&(one-1))};
                w[k]={U(r>>58),U(h>>58),0};
            }
        }
        #pragma omp for schedule(static,1)
        for(int t=0;t<lanes*214;t++){
            int lane=t/214;Sums* z=zbuf+lane*(N+1);
            for(const auto&r:base.planes[t%214]){
                int k=lane*N+r.id;auto v=sum[k];auto&j=w[k];
                auto fix=[&](I u,I Sums::*q){
                    I y=u-z[r.u].*q-z[r.v].*q+z[r.w].*q+z[r.x].*q+z[r.y].*q;
                    I k=(y+half)>>58;
                    I rem=y-one*k;z[r.id].*q=rem;
                    ambiguous|=(U(half-(rem<0?-rem:rem))<=margin);
                    return k;
                };
                I carry=fix(v.a,&Sums::a);
                j.carry=U(carry+8);
                j.lo+=U(64+fix(v.b,&Sums::b));
                if constexpr(D==2)j.hi+=U(64+fix(v.c-carry*I(residue),&Sums::c));
            }
        }
        #pragma omp for schedule(static)
        for(int t=0;t<total*ranges;t++){
            int j=t/ranges,begin=(t%ranges)*chunk,end=std::min(length,begin+chunk);
            const Field&g=b[j];const U*lo=drivers+j*D*cols;const U*hi=lo+cols;
            for(int k=begin;k<end;k++){
                auto v=w[k];int slot=(j*lanes+k/N)*D*N+k%N;
                W x=W(lo[count])*v.carry + W(lo[count+1])*v.lo;
                W y=0;
                if constexpr(D==2)y=W(hi[count])*v.carry+W(hi[count+1])*v.hi;
                for(int i=0;i<count;i++){
                    U f=alpha[i*length+k];
                    x+=W(lo[i])*f;
                    if constexpr(D==2)y+=W(hi[i])*f;
                }
                U u=g.plus(g.red(x),lo[count+2]);
                if constexpr(D==2){
                    U v=g.plus(g.red(y),hi[count+2]);
                    dst[slot+N]=v;
                    u=g.plus(u,g.red(W(lo[count+3])*v));
                }
                dst[slot]=u;
            }
        }
    }
    delete[] alpha;delete[] w;delete[] zbuf;delete[] sum;
    return ambiguous?8:0;
}
extern "C" int split_rns(int d,int count,int total,int lanes,int threads,const U*ps,const U*ys,
        const Scalar*fac,const U*drivers,const U*src,U residue,U margin,U*dst){
    if(d==1)return split<1>(count,total,lanes,threads,ps,ys,fac,drivers,src,residue,margin,dst);
    if(d==2)return split<2>(count,total,lanes,threads,ps,ys,fac,drivers,src,residue,margin,dst);
    return 2;
}
}

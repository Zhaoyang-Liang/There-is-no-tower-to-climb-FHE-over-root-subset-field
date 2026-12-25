// Generalization of the original split.cpp fixed-point conversion to 1..4 digits.
// The incoming rows are Schur residues. Carry decisions are taken in the
// monomial basis using the original triangular recurrence on the same 214 planes.
#include "quotient.cpp"
namespace qt {
inline W fixed(U x,U lo,U hi){return (W(x)*hi+U((W(x)*lo)>>64))>>6;}
template<int D>
int split(int count,int total,int lanes,int threads,const U*ps,const U*ys,
        const U*fac,const U*drivers,const U*src,const U*residue,U margin,U*dst) {
    if(count<1||count>21||total<count||total>32||lanes<1||lanes>8||
       threads<1||threads>48||margin>=U(half))return 2;
    Field a[21],b[32];
    W s=0;
    for(int j=0;j<count;j++){
       if(ps[j]<257||ps[j]>=(U(1)<<60)||!(ps[j]&1))return 2;
       a[j].init(ps[j]);s+=ps[j];
    }
    if(s>=(U(1)<<62)-128)return 2;
    for(int j=0;j<total;j++){
       if(ys[j]<257||ys[j]>=(U(1)<<60)||!(ys[j]&1))return 2;
       b[j].init(ys[j]);
    }
    for(int h=0;h<D;h++)if(residue[h]>=U(one))return 2;
    const int length=lanes*N,cols=count+4,ranges=(length+chunk-1)/chunk;
    const Basis &base=matrix();
    struct Sum {I v[D+1];};
    struct Whole {U v[D],carry;};
    auto sum=new Sum[length];
    auto zbuf=new Sum[lanes*(N+1)];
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
                I x=0;W v[D]={};
                for(int j=0;j<count;j++){
                    auto f=fac+j*(1+2*D);
                    U g=a[j].red(W(src[j*length+k])*f[0]);
                    alpha[j*length+k]=g;x+=a[j].frac(g);
                    for(int h=0;h<D;h++)v[h]+=fixed(g,f[1+2*h],f[2+2*h]);
                }
                sum[k].v[0]=x;
                for(int h=0;h<D;h++){
                    sum[k].v[1+h]=I(v[h]&(one-1));
                    w[k].v[h]=U(v[h]>>58);
                }
            }
        }
        #pragma omp for schedule(static,1)
        for(int t=0;t<lanes*214;t++){
            int lane=t/214;Sum* z=zbuf+lane*(N+1);
            for(const auto&r:base.planes[t%214]){
                int k=lane*N+r.id;const auto&v=sum[k];auto&j=w[k];
                auto fix=[&](I u,int h){
                    I y=u-z[r.u].v[h]-z[r.v].v[h]+z[r.w].v[h]+z[r.x].v[h]+z[r.y].v[h];
                    I c=(y+half)>>58;
                    I rem=y-one*c;z[r.id].v[h]=rem;
                    ambiguous|=(U(half-(rem<0?-rem:rem))<=margin);
                    return c;
                };
                I carry=fix(v.v[0],0);
                j.carry=U(carry+8);
                for(int h=0;h<D;h++)
                    j.v[h]+=U(64+fix(v.v[h+1]-carry*I(residue[h]),1+h));
            }
        }
        #pragma omp for schedule(static)
        for(int t=0;t<total*ranges;t++){
            int j=t/ranges,begin=(t%ranges)*chunk,end=std::min(length,begin+chunk);
            const Field&g=b[j];const U*ptr=drivers+j*D*cols;
            for(int k=begin;k<end;k++){
                const auto&v=w[k];int slot=(j*lanes+k/N)*D*N+k%N;
                W x[D];
                for(int h=0;h<D;h++){
                    auto r=ptr+h*cols;x[h]=W(r[count])*v.carry+W(r[count+1])*v.v[h];
                }
                for(int i=0;i<count;i++){
                    U f=alpha[i*length+k];
                    for(int h=0;h<D;h++)x[h]+=W(ptr[h*cols+i])*f;
                }
                U higher=0;
                for(int h=D-1;h>=0;--h){
                    auto r=ptr+h*cols;
                    U u=g.plus(g.red(x[h]),r[count+2]);
                    dst[slot+h*N]=h==D-1?u:g.plus(u,g.red(W(r[count+3])*higher));
                    higher=u;
                }
            }
        }
    }
    delete[] alpha;delete[] w;delete[] zbuf;delete[] sum;
    return ambiguous?8:0;
}
extern "C" int split_rns(int d,int count,int total,int lanes,int threads,const U*ps,const U*ys,
        const U*fac,const U*drivers,const U*src,const U*residue,U margin,U*dst){
#define CASE(D) case D:return split<D>(count,total,lanes,threads,ps,ys,fac,drivers,src,residue,margin,dst)
    switch(d){ CASE(1); CASE(2); CASE(3); CASE(4); default:return 2; }
#undef CASE
}
}

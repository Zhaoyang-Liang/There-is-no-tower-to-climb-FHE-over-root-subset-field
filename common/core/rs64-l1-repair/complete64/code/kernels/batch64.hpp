// Backport of even-m/m74/next/{batch.cpp,weight_batch.py}.
// Included at the end of the original bitlane spectra translation unit.
// core27 keeps the two direct numerators in Montgomery form until switching.
#include <omp.h>
namespace batch64 {
constexpr int N=41664, F=341376, tile=16384, pieces=(F+tile-1)/tile;
static_assert(F==128*127*126/6);
extern "C" int port_raw(int nt,int n,int g,int workers,const U*ps,const U*roots,
        const U*const* inputs,const int* groups,const U*norm,U*scratch,U*hold,U*out,double*tm){
    if(nt<1||nt>16||n<1||n>16||g<1||g>4||workers<1)return 1;
    int width=2*n, q=nt*2, rows=q*g;
    for(int j=0;j<nt;j++)if(!spectra::ok(64,ps[j]))return 2;
    for(int j=0;j<g;j++){
        const int* r=groups+18*j;
        if(r[0]<1||r[0]>8||r[1]<0||r[1]>1)return 3;
        for(int k=0;k<2*r[0];k++)if(r[2+k]<0||r[2+k]>=n)return 4;
    }
    auto& axis=bitlane::plan(64);
    U*third=scratch+size_t(q)*width*F;
    int bad=0;
    double start=omp_get_wtime();
    #pragma omp parallel num_threads(workers) reduction(|:bad)
    {
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<q*width;t++){
            int k=t/width,i=t%width,j=k/2;
            axis.forward(inputs[i/2]+size_t(2*k+i%2)*N,ps[j],roots[j],scratch+size_t(t)*F);
        }
        #pragma omp master
        tm[0]=omp_get_wtime()-start;
        #pragma omp for schedule(dynamic,2)
        for(int a=0;a<rows*pieces;a++){
            int t=a/pieces,lo=a%pieces*tile,hi=std::min(F,lo+tile);
            int j=t/(2*g),lane=t%2;
            const int*r=groups+18*(t/2%g);
            const U*base=scratch+size_t(2*j+lane)*width*F;
            const U*left[8],*right[8];
            for(int k=0;k<r[0];k++){
                left[k]=base+2*r[2*k+2]*F;
                right[k]=base+2*r[2*k+3]*F;
            }
            U p=ps[j]; spectra::Red red(p);
            U*x=hold+size_t(t)*2*F,*y=x+F,*z=third+size_t(t)*F;
            const U*w=norm+size_t(j)*F;
            auto sign=[&](U v){return r[1]&&v?p-v:v;};
            auto emit=[&](int i,W a,W b,W c){
                x[i]=sign(red(a));y[i]=sign(red(b));z[i]=sign(red(W(red(c))*w[i]));
            };
            if(r[0]==1){
                auto u=left[0],v=right[0];
                if(u==v){
                    for(int i=lo;i<hi;i++)emit(i,W(u[i])*u[i],W(2*u[i])*u[F+i],W(u[F+i])*u[F+i]);
                }else{
                    for(int i=lo;i<hi;i++)emit(i,W(u[i])*v[i],W(u[i])*v[F+i]+W(u[F+i])*v[i],W(u[F+i])*v[F+i]);
                }
            }else{
                for(int i=lo;i<hi;i++){
                    W a=0,b=0,c=0;
                    for(int k=0;k<r[0];k++){
                        U l=left[k][i],h=left[k][F+i],u=right[k][i],v=right[k][F+i];
                        a+=W(l)*u;b+=W(l)*v+W(h)*u;c+=W(h)*v;
                    }
                    emit(i,a,b,c);
                }
            }
        }
        #pragma omp master
        tm[1]=omp_get_wtime()-start;
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<rows;t++){
            int j=t/(2*g);
            bad|=axis.inverse(third+size_t(t)*F,ps[j],roots[j],out+size_t(t)*N);
        }
    }
    tm[2]=omp_get_wtime()-start;
    return bad;
}
template<int d> int switching(int nt,int lanes,int count,int workers,int neg,
        const U*ps,const U*roots,const U*digits,const U*key,const U*hold,
        const U*const*weights,U*scratch,U*out,double*tm){
    if(nt<1||nt>32||lanes<1||lanes>8||d<1||d>15||count<1||count>nt||workers<1)return 1;
    for(int j=0;j<nt;j++)if(!spectra::ok(64,ps[j]))return 2;
    const int q=nt*lanes;
    auto& axis=bitlane::plan(64);
    U*dst=scratch+size_t(q)*d*F;
    double start=omp_get_wtime();
    int bad=0;
    #pragma omp parallel num_threads(workers) reduction(|:bad)
    {
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<q*d;t++){
            int j=t/(lanes*d);
            axis.forward(digits+size_t(t)*N,ps[j],roots[j],scratch+size_t(t)*F);
        }
        #pragma omp master
        tm[0]=omp_get_wtime()-start;
        #pragma omp for schedule(dynamic,2)
        for(int a=0;a<q*pieces;a++){
            int t=a/pieces,j=t/lanes,lo=a%pieces*tile,hi=std::min(F,lo+tile);
            U p=ps[j];spectra::Red red(p);
            const U*src=scratch+size_t(t)*d*F;
            const U*k=key+size_t(j)*d*2*F;
            U*z=dst+size_t(t)*2*F;
            const U*h=j<count?hold+size_t(t)*2*F:nullptr;
            const U*w=j<count?weights[j]:nullptr;
            for(int i=lo;i<hi;i++){
                W x=0,y=0;
                for(int r=0;r<d;r++){
                    U u=src[r*F+i];
                    x+=W(u)*k[(2*r)*F+i];y+=W(u)*k[(2*r+1)*F+i];
                }
                if(h){x+=W(neg?p-h[i]:h[i])*w[i];y+=W(neg?p-h[i+F]:h[i+F])*w[i];}
                z[i]=red(x);z[i+F]=red(y);
            }
        }
        #pragma omp master
        tm[1]=omp_get_wtime()-start;
        #pragma omp for schedule(dynamic,1)
        for(int t=0;t<2*q;t++){
            int j=t/(2*lanes);
            bad|=axis.inverse(dst+size_t(t)*F,ps[j],roots[j],out+size_t(t)*N);
        }
    }
    tm[2]=omp_get_wtime()-start;
    return bad;
}
extern "C" int port_switch(int nt,int lanes,int d,int count,int workers,int neg,
        const U*ps,const U*roots,const U*digits,const U*key,const U*hold,
        const U*const*weights,U*scratch,U*out,double*tm){
    switch(d){
        case 2:return switching<2>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 3:return switching<3>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 4:return switching<4>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 5:return switching<5>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 6:return switching<6>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 7:return switching<7>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 8:return switching<8>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 9:return switching<9>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 10:return switching<10>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 11:return switching<11>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 12:return switching<12>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 13:return switching<13>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 14:return switching<14>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        case 15:return switching<15>(nt,lanes,count,workers,neg,ps,roots,digits,key,hold,weights,scratch,out,tm);
        default:return 9;
    }
}
}

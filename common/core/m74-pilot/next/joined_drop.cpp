// The numerator with short basis m contributes only to primes in m.
// For all other primes the multiplier T/m is zero. The first source
// uses the actual prime pitch of a contiguous batch of ciphertexts.
#include "quotient.cpp"
namespace qt {
extern "C" int numerator(int kept,int tail,int n,int active,int pitch,int threads,
           const U**src,const U*primes,const U*drivers,U margin,
           U*alpha,I*frac,I*center,int8_t*corr,U*dst){
    if(kept<=0||tail<=0||active<kept||active>tail+kept||n<1||pitch<1||pitch>4||
       n+tail>32||tail>16||kept+tail>40||margin>=U(half)||threads<1||threads>48)return 2;
    const int width=n+tail+1,sections=(extent+chunk-1)/chunk;
    Field f[40];
    for(int j=0;j<kept+tail;j++){
        if(primes[j]<113||primes[j]>=(U(1)<<60)||!(primes[j]&1))return 2;
        f[j].init(primes[j]);
        if(j>=active){
            for(int h=2;h<=n;h++)if(drivers[j*width+h])return 3;
            if(drivers[j*width])return 4;
        }
    }
    const auto&basis=matrix();
    unsigned ambiguous=0;
    #pragma omp parallel num_threads(threads) reduction(|:ambiguous)
    {
        #pragma omp for schedule(static)
        for(int h=0;h<sections;h++){
            int first=chunk*h,stop=std::min(first+chunk,extent);
            std::fill(frac+first,frac+stop,I(0));
            for(int j=0;j<tail;j++){
                int r=kept+j;const U*row=drivers+r*width;
                const Field&g=f[r];
                const U*base=src[0]+r*pitch*extent;
                auto record=[&](int k,U x){
                    alpha[j*extent+k]=x;frac[k]+=g.frac(x);
                };
                if(r>=active||n==1){
                    for(int k=first;k<stop;k++)record(k,g.red(W(base[k])*row[1]));
                }else{
                    for(int k=first;k<stop;k++){
                        W a=W(base[k])*row[1];
                        for(int i=1;i<n;i++)a+=W(src[i][r*extent+k])*row[1+i];
                        U x=g.red(a);
                        if(k==0||k==2*N)x=g.plus(x,row[0]);
                        record(k,x);
                    }
                }
            }
        }
        #pragma omp for schedule(static,1)
        for(int task=0;task<4*214;task++){
            int lane=task/214;I*z=center+lane*(N+1);
            for(auto row:basis.planes[task%214]){
                int at=lane*N+row.id;
                I y=frac[at]-z[row.u]-z[row.v]+z[row.w]+z[row.x]+z[row.y];
                I k=(y+half)>>58;I a=y-one*k;
                z[row.id]=a;corr[at]=int8_t(k);
                ambiguous|=(U(half-(a<0?-a:a))<=margin);
            }
        }
        #pragma omp for schedule(static)
        for(int id=0;id<sections*kept;id++){
            int j=id/sections,first=chunk*(id%sections),stop=std::min(first+chunk,extent);
            const U*row=drivers+j*width;
            const Field&g=f[j];const U*base=src[0]+j*pitch*extent;
            for(int k=first;k<stop;k++){
                W a=W(base[k])*row[1];
                for(int i=1;i<n;i++)a+=W(src[i][j*extent+k])*row[1+i];
                for(int i=0;i<tail;i++)a+=W(alpha[i*extent+k])*row[1+n+i];
                U x=g.red(a);
                if(k==0||k==2*N)x=g.plus(x,row[0]);
                U y=x+g.p+I(corr[k]);
                if(y>=g.p)y-=g.p;
                if(y>=g.p)y-=g.p;
                dst[j*extent+k]=y;
            }
        }
    }
    return ambiguous?8:0;
}
}

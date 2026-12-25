    // DIF when the upper halves of the first two coordinates are all zero.
    // For i<j there is just one occupied corner. Crossed pair has negative orientation.
    void expand_first(Vec& a) const {
        for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
            const U *x=&a[index(i,j)];
            U *b=&a[index(i,j+m)],*c=&a[index(j,i+m)],*d=&a[index(i+m,j+m)];
            auto wi=cube.forward[i],wj=cube.forward[j];
            Factor both(mul(wi.w,wj.w,p),p);
            for(int t=0;t<n;t++){
                b[t]=wj(x[t]);c[t]=sub(0,wi(x[t]),p);d[t]=both(x[t]);
            }
        }
    }
    // Last inverse DIT butterfly and X^m = X-2. Delay the high carry by one.
    void final_fold(U* v,const Factor& scale) const {
        for(int h=1;h<m;h*=2)
            for(int j=0;j<h;j++){
                auto w=cube.backward[j*(m/h)];
                for(int i=j;i<n;i+=2*h)fly122<true>(v[i],v[i+h],w);
            }
        U carry=0;
        for(int j=0;j<m;j++){
            U x=v[j],y=cube.backward[j](v[j+m]);
            U high=sub(x,y,p);
            U low=add(x,y,p);
            v[j]=scale(add(sub(low,add(high,high,p),p),carry,p));
            carry=high;
        }
        if(carry)throw 1; // support excludes degree 2m-1
    }

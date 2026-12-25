// A transform at the four nonzero multiples of d is a length-five
// transform of the five hyperplane sums with normal d. Representatives
// of the 31 lines are (1,b,c), (0,1,c), and (0,0,1).
template<int D> static inline V line5(const V*x,int i){
    // Sum x[a,b] over a+D*b=i. D=5 denotes b=i.
    constexpr int n=5;
    auto get=[=](int b){
        if constexpr(D==5)return x[b*n+i];
        return x[((i+25-D*b)%5)*n+b];
    };
    return (get(0)+get(1))+(get(2)+get(3))+get(4);
}
inline V reduce10(V x)const{return red(trim(trim(x,P*8),P*4));}
template<int A,int B,int D> inline void ray(const V*x,V*y)const{
    alignas(64) V q[5];
    #pragma GCC unroll 5
    for(int i=0;i<5;i++)q[i]=reduce10(line5<D>(x,i));
    butterfly<5,1>(q);
    #pragma GCC unroll 4
    for(int t=1;t<5;t++){
        constexpr int z=D==5?1:D;
        y[25*((t*A)%5)+5*((t*B)%5)+(t*z)%5]=q[t];
    }
    if constexpr(D==5)y[0]=q[0];
}
template<int D> inline void fan(const V*x,V*y)const{
    alignas(64) V q[25];
    for(int i=0;i<5;i++){
        #pragma GCC unroll 5
        for(int z=0;z<5;z++){
            V a{};
            #pragma GCC unroll 5
            for(int j=0;j<5;j++){
                int h=D==5?5*j+i:5*((i+25-D*j)%5)+j;
                a+=x[h*5+z];
            }
            q[i*5+z]=trim(trim(a,P*4),P*2);
        }
    }
    constexpr int a=D==5?0:1,b=D==5?1:D;
    ray<a,b,0>(q,y);ray<a,b,1>(q,y);ray<a,b,2>(q,y);
    ray<a,b,3>(q,y);ray<a,b,4>(q,y);
    if constexpr(D==5)ray<0,0,5>(q,y);
}
__attribute__((noinline)) void directions5(V*x)const{
    alignas(64) V out[125];
    fan<0>(x,out);fan<1>(x,out);fan<2>(x,out);
    fan<3>(x,out);fan<4>(x,out);fan<5>(x,out);
    for(int j=0;j<125;j++)x[j]=out[j];
}

#pragma once
// Independent high powers of u are available in packed (x<y,v) rows.
// Recover the two missing powers in the reference order once every high
// slice has completed. A scalar lane needs only the b=0, a=0 moment.
extern "C" int rs_collect(int m,U p,U omega,const U* slices,U* dest,int scalar){
    if(m<8||m>64||(m&(m-1))||p>=(U(1)<<60)||p<5||!dest||!slices||scalar<0||scalar>1)return 1;
    try{
        Triangle122 a(m,p,omega);
        Moments123 z(a,0,scalar?1:m-3,scalar,dest,a.oriented);
        Recover rec(a);
        for(int t=m-1;t>=2;--t){
            if(t<m-1)rec.advance();
            const U* row=slices+size_t(t-2)*a.pairs*m;
            for(int x=0;x<m;x++)for(int y=x+1;y<m;y++,row+=m){
                z.inject123(x,y,t,row);
                rec.inject(x,y,row);
            }
        }
        rec.finish(z);
        z.correct();
    }catch(...){return 2;}
    return 0;
}

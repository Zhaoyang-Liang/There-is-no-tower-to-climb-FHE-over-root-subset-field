        const int mode=MODE123;
        const size_t S=a.size,D=size_t(3*L)*N;
        Vec w(S),f;
        struct Pair {int a,b,x,y;};
        std::vector<Pair> pairs;
        std::vector<int> taken(ne,0);
        // Four edges must match exactly. Their indices refer to identical integer weights.
        if(no==2&&!cached){
            auto find=[&](int r,int i,int o,int sign){
                for(int j=0;j<ne;j++){
                    const int *e=edges+4*j;
                    if(!taken[j] && e[0]==r && e[1]==i && e[2]==o && e[3]==sign)return j;
                }
                return -1;
            };
            for(int j=0;j<ne;j++){
                const int *e=edges+4*j;
                if(taken[j]||e[2]!=0||e[3]!=1)continue;
                for(int l=0;l<ne;l++){
                    const int *g=edges+4*l;
                    if(taken[l]||g[0]==e[0]||g[1]!=e[1]||g[2]!=1||g[3]!=1)continue;
                    for(int i=0;i<ni;i++)if(i!=e[1]){
                        int r=find(e[0],i,1,1),s=find(g[0],i,0,-1);
                        if(r==-1||s==-1)continue;
                        taken[r]=taken[s]=taken[l]=taken[j]=1;
                        pairs.push_back({e[0],g[0],e[1],i});
                        break;
                    }
                    if(taken[j])break;
                }
            }
        }
        U root=power(omega,m/2,p),half=(p+1)/2;
        Factor I(root,p),negI(p-root,p),Half(half,p),halfI(mul(half,root,p),p);
        std::vector<Vec> prep;
        if(!pairs.empty())f.resize(S);
        if(mode>=2)for(auto pair:pairs){
            size_t r=prep.size();
            for(int h=0;h<4;h++)prep.emplace_back(S);
            for(int h=0;h<2;h++){
                auto &u=prep[r+h],&v=prep[r+h+2];
                const U* xx=x[2*pair.x+h]; const U* yy=x[2*pair.y+h];
                for(size_t k=0;k<S;k++){U t=I(yy[k]);u[k]=add(xx[k],t,p);v[k]=sub(xx[k],t,p);}
            }
        }
        std::vector<Vec> sums(2*no,Vec(S));
        for(int t=m-1;t>=2;t--){
            for(auto &s:sums)std::fill(s.begin(),s.end(),0);
            for(size_t r=0;r<pairs.size();r++){
                auto pair=pairs[r];
                if(mode==1){
                    a.transform_weight(w,t,weights+D*pair.a);a.transform_weight(f,t,weights+D*pair.b);
                }else{
            a.pair_weight(w,f,t,weights+D*pair.a,weights+D*pair.b,Half,halfI);
            // pair weight done
                }
                for(int h=0;h<2;h++){
                    const U* xx=mode==1?x[2*pair.x+h]:prep[4*r+h].data();
                    const U* yy=mode==1?x[2*pair.y+h]:prep[4*r+h+2].data();
                    auto &u=sums[h],&v=sums[h+2];
                    for(size_t k=0;k<S;k++){
                        U l=a.cube.product(w[k],xx[k]),q=a.cube.product(f[k],yy[k]);
                        if(mode==1){
                            u[k]=add(u[k],sub(l,q,p),p);
                            v[k]=add(v[k],add(a.cube.product(f[k],xx[k]),a.cube.product(w[k],yy[k]),p),p);
                        }else{
                            u[k]=add(u[k],l,p);v[k]=add(v[k],q,p);
                        }
                    }
                }
            }
            if(mode>=2&&!pairs.empty())for(int h=0;h<2;h++){
                auto &u=sums[h],&v=sums[h+2];
                for(size_t k=0;k<S;k++){U d=sub(u[k],v[k],p);u[k]=add(u[k],v[k],p);v[k]=negI(d);}
            }

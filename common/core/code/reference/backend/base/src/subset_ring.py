"""Exact Schur arithmetic for k=3 in the factor order of X^m-X+2.
e_r is the t^r coefficient of wedge^3(I+t*C). Integer arithmetic is exact.
Floating-point embeddings are independent diagnostic observations.
"""
import itertools
import math

def centered(x, q):
    return (int(x)+q//2)%q-q//2

def round_div(x, q):
    return (2*int(x)+q)//(2*q)

class SubsetRing:
    def __init__(self,m):
        self.m=m
        self.subsets=list(itertools.combinations(range(m),3))
        self.n=len(self.subsets)
        self.index={s:i for i,s in enumerate(self.subsets)}
        self.partitions=[(j[2]-2,j[1]-1,j[0]) for j in self.subsets]
        self.one=[0]*self.n
        self.one[0]=1
        self.transitions={}
        for r in (1,2,3):
            entries=[]
            for col,source in enumerate(self.subsets):
                terms={}
                for positions in itertools.combinations(range(3),r):
                    choices=[]
                    for axis,power in enumerate(source):
                        if axis not in positions:
                            choices.append([(power,1)])
                        elif power+1<m:
                            choices.append([(power+1,1)])
                        else:
                            choices.append([(1,1),(0,-2)])
                    for term in itertools.product(*choices):
                        powers=[t[0] for t in term]
                        if len(set(powers))<3: continue
                        parity=sum(powers[i]>powers[j] for i in range(3) for j in range(i+1,3))
                        value=(-1)**parity*math.prod(t[1] for t in term)
                        row=self.index[tuple(sorted(powers))]
                        terms[row]=terms.get(row,0)+value
                entries.extend((row,col,v) for row,v in terms.items() if v)
            self.transitions[r]=entries

    def normalize(self,x,q=None):
        return [int(v) for v in x] if q is None else [centered(v,q) for v in x]

    def add(self,x,y,q=None):
        return self.normalize([a+b for a,b in zip(x,y)],q)

    def scale(self,x,c,q=None):
        return self.normalize([c*a for a in x],q)

    def elementary(self,x,r,q=None):
        result=[0]*self.n
        for row,col,value in self.transitions[r]:
            result[row]+=value*x[col]
        return self.normalize(result,q)

    def complete(self,x,degree,q=None):
        result=[list(x)]
        for j in range(1,degree+1):
            value=[0]*self.n
            for r in range(1,min(3,j)+1):
                term=self.elementary(result[j-r],r,q)
                value=[a+(-1)**(r+1)*b for a,b in zip(value,term)]
            result.append(self.normalize(value,q))
        return result

    def multiply(self,x,y,q=None):
        # s_(a+c,b+c,c) = e3^c (h_a*h_b - h_(a+1)*h_(b-1)).
        out=[0]*self.n
        by_c={}
        for coef,(l1,l2,c) in zip(x,self.partitions):
            if coef: by_c.setdefault(c,[]).append((l1-c,l2-c,coef))
        shifted=list(y)
        for c in range(max(by_c,default=-1)+1):
            if c in by_c:
                terms=by_c[c]
                max_a=max(a for a,b,coef in terms)+1
                first=self.complete(shifted,max(b for a,b,coef in terms),q)
                needed={b for a,b,coef in terms}|{b-1 for a,b,coef in terms if b}
                second={b:self.complete(first[b],max_a,q) for b in needed}
                for a,b,coef in terms:
                    high=second[b][a]
                    low=second[b-1][a+1] if b else [0]*self.n
                    out=[z+coef*(u-v) for z,u,v in zip(out,high,low)]
                out=self.normalize(out,q)
            shifted=self.elementary(shifted,3,q)
        return out

    def phase(self,c,s,q):
        return self.add(c[0],self.multiply(c[1],s,q),q)

    def rescale(self,c,divisor,q):
        return tuple(self.normalize([round_div(x,divisor) for x in part],q//divisor) for part in c)

    def roots_and_embedding(self):
        import numpy as np
        zeta=np.exp((2*np.arange(self.m)+1)*1j*np.pi/self.m)
        roots=zeta.copy()
        for _ in range(50): roots=zeta*np.exp(np.log(2-roots)/self.m)
        V=roots[:,None]**np.arange(self.m)[None,:]
        W=np.empty((self.n,self.n),dtype=complex)
        cols=np.array(self.subsets)
        for row,S in enumerate(self.subsets):
            minor=V[np.array(S)[:,None,None],cols.T[None,:,:]]
            determinants=(minor[0,0]*(minor[1,1]*minor[2,2]-minor[1,2]*minor[2,1])
                          -minor[0,1]*(minor[1,0]*minor[2,2]-minor[1,2]*minor[2,0])
                          +minor[0,2]*(minor[1,0]*minor[2,1]-minor[1,1]*minor[2,0]))
            delta=math.prod(roots[S[j]]-roots[S[i]] for i in range(3) for j in range(i+1,3))
            W[row]=determinants/delta
        return roots,V,W


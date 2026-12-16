"""Enumerate ALL m<L_n with sigma(m)>sigma(L_n), via exact rational power penalties.
For a winner, W=(sigma(m)/m / (sigma(L)/L))^K * L/m > 1.
For one prime p with m-part u and L-part a, the factor of W is
[(pu-1)a / ((pa-1)u)]^K * a/u. Ratio to preceding factor is
(1+(p-1)/(p(pu-1)))^K/p when going from u to pu. This decreases
to 1/p. For p>n, its first value (1+1/p)^K/p is decreasing in p.
S is the product of ALL local maxima. Discard a replacement iff even
the product with all other local maxima is <=1. Generate each remaining
combination once in increasing order of move index, bounding W from
above by upward-rounded dyadics. No log evaluation or heuristic cutoff.
"""
from fractions import Fraction as F
import itertools,json,sys,bisect
B = 1 << 112

def primes():
    seen = []
    for x in itertools.count(2):
        for p in seen:
            if p*p>x: break
            if x%p==0: break
        if not seen or p*p>x:
            seen.append(x)
            yield x

def up(t):
    return (t.numerator*B+t.denominator-1)//t.denominator

def exhaustive(n):
    k=29*n//5
    S=F(1)
    L=D=M=T=1
    base=[]
    def factor(p,u,a):
        return F((p*u-1)*a,(p*a-1)*u)**k*F(a,u)
    for p in primes():
        a=1
        while a*p<=n: a*=p
        L*=a
        D*=(p*a-1)//(p-1)
        u=1
        while (p*u*p-1)**k>p*(p*(p*u-1))**k:
            u*=p
        if p>n and u==1 and factor(p,p,1)*S<=1:
            cutoff=p
            break
        S*=factor(p,u,a)
        M*=u
        T*=(p*u-1)//(p-1)
        base.append((p,a,u))
    moves=[]
    if any(p>n and u>1 for p,a,u in base):raise ArithmeticError
    for j,(p,a,u) in enumerate(base):
        v=1
        while True:
            if u!=v:
                ratio=factor(p,v,u)
                if ratio*S>1:
                    moves.append((up(ratio),j,u,v,p*u-1,p*v-1,p))
                elif v>u: break
            v*=p
    moves.sort(reverse=True)
    def visit(seq,i,used,m,t,bound):
        yield m,t
        for j in range(i,len(seq)):
            r,id_,u,v,h,g,p=seq[j]
            if bound*r<=B*B:break
            if not (used>>id_)&1:
                yield from visit(seq,j+1,used|(1<<id_),m//u*v,t*g//h,(bound*r+B-1)//B)
    # Outside primes all maximize at exponent zero, so these two halves multiply independently.
    X=sorted(visit([a for a in moves if a[-1]>n],0,0,1,1,up(S)))
    nums=[b for b,f in X]
    if not F(200,199)**(k+1)>S:raise ArithmeticError
    winners=[];count=0
    for m,f in visit([a for a in moves if a[-1]<=n],0,0,M,T,up(S)):
        count+=1
        if m>=L:continue
        start=bisect.bisect_right(nums,199*L//(200*m))
        for z in range(start,len(X)):
            b,h=X[z]
            if m*b>=L:break
            if f*h>D:winners.append((F(n*(f*h-D),D),F(m*b,L)))
    return dict(n=n,K=k,cutoff=cutoff,visits=[count,len(X)],count=len(winners),
                scores=[list(map(str,x)) for x in sorted(winners,reverse=True)])
if __name__=='__main__':
    print(json.dumps(exhaustive(int(sys.argv[1])),indent=1))

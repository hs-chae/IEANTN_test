from math import prod, isqrt
from fractions import Fraction as F

def prime(z):
    return z>=2 and all(z%d for d in range(2,isqrt(z)+1))

def run(n,S):
    assert n>=9968**2 and len(S)<=4 and all(map(prime,S))
    P,Q=[],[]
    for z in range(isqrt(n)+1,isqrt(111**2*n//10000)+1):
        if z not in S and prime(z):
            P.append(z)
            if len(P)==60: break
    z=n
    while 107*z>100*n and len(Q)<36:
        if z not in S and prime(z): Q.append(z)
        z-=1
    assert len(P)==60 and len(Q)==36 and max(P)<min(Q)
    X=F(prod(Q),prod(P))
    k=(X.numerator-1)//X.denominator
    while any(k%s==0 for s in S): k-=1
    assert (1-F(1,10*n))*X<=k<X
    lower=(k/X)*prod(1+F(1,p*p+p) for p in P)/prod(1+F(1,r) for r in Q)
    score=n*(lower-1)
    assert score>9 and (n//1)**5//40000000>=n**4
    print(n, min(P),max(P),min(Q),max(Q),k,score//1)

run(9968**2,{3,5,7,11})
run(9968**2,{2,9973,10007,1000000007})
run(10000000001,{3,100003,100019,100043})

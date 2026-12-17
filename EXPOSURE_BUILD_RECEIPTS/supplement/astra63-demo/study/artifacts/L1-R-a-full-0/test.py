from math import isqrt, prod
from fractions import Fraction as F
from itertools import combinations

def prime(u):
    return u >= 2 and all(u % i for i in range(2,isqrt(u)+1))

for n in [9968**2,9968**2+1,10007**2-1,10007**2]:
    x=isqrt(n)
    ps=[p for p in range(x+1,isqrt(121*n//100)+1) if prime(p)]
    qs=[]
    for q in range(n,100*n//107,-1):
        if prime(q):
            qs.append(q)
            if len(qs)==40:
                break
    assert len(ps)>=60 and len(qs)==40
    S=[2,3,5,7,11,13,ps[0],ps[1],qs[0],qs[1]]
    A=ps[-50:]
    D=qs[-30:]
    P,Q=prod(A),prod(D)
    lo=(10*n-1)*Q//(10*n*P)+1
    hi=(Q-1)//P
    count=0
    for k in range(len(S)+1):
        for sub in combinations(S,k):
            d=prod(sub)
            count+=(-1)**k*(hi//d-(lo-1)//d)
    assert count**2>n**5 and count>0
    ratio=prod(1+F(1,p*(p+1)) for p in A)*prod(F(q,q+1) for q in D)
    c=n*(F(lo*P,Q)*ratio-1)
    assert c>9
    print(n,len(ps),len(str(count)),c*1000//1)

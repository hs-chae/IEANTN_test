from math import isqrt, prod
from fractions import Fraction as F
from itertools import combinations
from bisect import bisect_right

def prime(p):
    return p >= 2 and all(p % i for i in range(2,isqrt(p)+1))

# Test finite occupancy: the count can fall only at a prime.
T = 11562
ps = [p for p in range(T,100001) if prime(p)]
print("min (count, endpoint)",min(
    (bisect_right(ps,101*y//100)-bisect_right(ps,y),y)
    for y in [T]+ps if y <= 89693))
assert (1+F(1,11**3))**9 < F(101,100)
def run(n,S):
    assert len(S)<=9 and all(prime(s) for s in S)
    P,Q=[],[]
    for p in range(isqrt(n)+1,n):
        if p not in S and prime(p): P.append(p)
        if len(P)==36: break
    for q in range(n,0,-1):
        if q not in S and prime(q): Q.append(q)
        if len(Q)==21: break
    assert len(P)==36 and len(Q)==21
    assert (50*max(P))**2<=53**2*n and min(Q)*53>50*n
    R=F(prod(Q),prod(P))
    lo=R*(1-F(1,4*n))
    ceil=lambda z: -(-z.numerator//z.denominator)
    count=sum((-1)**i*(ceil(R/prod(C))-ceil(lo/prod(C)))
              for i in range(len(S)+1) for C in combinations(S,i))
    assert count*64**3>n*n
    k=ceil(R)-1
    while any(k%s==0 for s in S): k-=1
    assert lo<=k<R
    bound=k/R*prod(1+F(1,p*(p+1)) for p in P)*prod(F(q,q+1) for q in Q)
    assert n*(bound-1)>9
    print(n, S, "count",count,"k",k,"floor certified gain coefficient",
          (n*(bound-1))//1)
run(T*T,[3,5,7,11,13,17])
run(T*T,[2,3,5,7,11,13,17,19,23])
run(T*T+1,ps[:9])

"""Run with Python 3.9+ without -O. Only exact arithmetic."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import combinations, islice
from bisect import bisect_right

T=9968
N=T*T
r=F(101,100)
assert r**14<F(115,100) and r**5<F(106,100) and r**458<100
assert r**14+r**7/T+F(1,N)<F(1151,1000)<F(100,86)
assert 44*F(86,100)-30*F(106,100)-F(N,N-1)>5
assert F(N**7,600)-32>F(N**7,700)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def occupancy():
    ps=[p for p in range(2,100001) if prime(p)]
    # Between successive prime left endpoints the count cannot decrease.
    lo=min((bisect_right(ps,101*y//100)-bisect_right(ps,y), y)
           for y in [T]+[p for p in ps if T<p<=89693])
    assert lo[0]>=7
    print("occupancy minimum and first attaining endpoint",lo)

def pools(n):
    low=list(islice((p for p in range(isqrt(n)+1,n+1) if prime(p)),49))
    high=list(islice((p for p in range(n,0,-1) if prime(p)),35))
    assert len(low)==49 and low[-1]**2<=n*r**14
    assert len(high)==35 and high[-1]*r**5>n and high[-1]>low[-1]
    return low,high

def test(n,p,q,S):
    assert len(S)<=5 and all(map(prime,S))
    P=[k for k in p if k not in S][:44]
    Q=[k for k in q if k not in S][:30]
    A,D=prod(P),prod(Q)
    first=(n-1)*D//(n*A)+1
    last=(D-1)//A
    count=0
    for i in range(len(S)+1):
        for subset in combinations(S,i):
            k=prod(subset)
            count+=(-1)**i*(last//k-(first-1)//k)
    assert 700*count>n**7
    u=last
    while gcd(u,prod(S))!=1:
        u-=1
    assert first<=u and gcd(A*D*u,prod(S))==1
    ratio=F(u*A,D)
    assert 1-F(1,n)<ratio<1
    bound=ratio*prod(1+F(1,k*k+k) for k in P)*prod(F(k,k+1) for k in Q)
    assert bound>1+F(5,n)
    print(n,sorted(S),"floor scaled gain bound",int((bound-1)*n))
    if n==N and S=={2,3,5,7,11}:
        print("u",u,"count",count)

if __name__=="__main__":
    assert __debug__
    occupancy()
    for n in [N,N+1,10**8-1,10**9+7]:
        p,q=pools(n)
        for S in [{2,3,5,7,11},set(p[:5]),set(q[:5]),{3,p[0],q[0],2147483647}]:
            test(n,p,q,S)

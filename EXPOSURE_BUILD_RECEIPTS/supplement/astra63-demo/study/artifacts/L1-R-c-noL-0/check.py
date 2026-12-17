"""Run with python3 (assertions on). All decisions use integers or Fraction."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import count

def transfer(T, r, K, s, i, j, a, b):
    """For rational r, integer T. Certify a lower coefficient at all n>=T^2.
    Specialize H=n^2/10^6, require R>nH. Return rational strict bound.
    """
    assert isinstance(r, F) and r>1 and T>=2 and min(K,i,j,a,b)>0 and s>=0
    U, V = r**i, r**j
    assert a+s<=K*i and b+s<=K*j and U*V<T
    assert 2*b-a>=6 and U**a*V**b<10**6*T**(2*b-a-6)
    assert F(T**4,10**6*(s+1))>2**s
    return a/(U**2+U/T+F(1,T*T))-b*V-F(T*T,T*T-1)

T=9968
n=T*T
r=F(101,100)
assert r**12<F(1127,1000) and r**7<F(1073,1000)
assert r**24+r**12/T+F(1,n)<F(1272,1000)
assert r**100<F(271,100) and F(271,100)**13<10**6
assert 80/F(1272,1000)-43*F(1073,1000)-F(n,n-1)>F(157,10)
assert F(n*n,10**7)>16
for args in [(7,4,12,7,80,43),(5,10,12,9,50,31)]:
    c=transfer(T,r,*args)
    print(args,'lower coefficient in thousandths:',int(1000*c))
    assert c>(F(157,10) if args[0]==7 else 4)

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def sample(N):
    x=isqrt(N)
    qs=[q for q in range(x+1,2*x) if prime(q)]
    ps=[p for p in range(N,N-3000,-1) if prime(p)]
    for S in [(3,5,7,11),(2,qs[0],ps[0],1000000007),
              tuple(qs[:4]),tuple(ps[:4])]:
        assert all(map(prime,S))
        q=[v for v in qs if v not in S][:80]
        p=[v for v in ps if v not in S][:43]
        assert len(q)==80 and len(p)==43
        assert q[0]**2>N and q[-1]**2<=N*r**24 and N<p[-1]*r**7
        P,Q=prod(p),prod(q)
        f=next(v for v in count((P-1)//Q,-1) if gcd(v,prod(S))==1)
        assert 0<(P-Q*f)*10**6<=Q*N*N and f>0
        lower=F(Q*f,P)*prod(F(t*t+t+1,t*t+t) for t in q)*prod(F(t,t+1) for t in p)
        gain=N*(lower-1)
        assert gain>F(157,10)
        print(N,S,'scaled strict-target test; lower thousandths',int(1000*gain))
sample(n)
sample(n-1+2*T)

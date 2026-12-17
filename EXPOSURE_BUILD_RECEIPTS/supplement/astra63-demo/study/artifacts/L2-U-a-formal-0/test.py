"""Exact integer and rational checks. Run without -O."""
from math import isqrt, prod, gcd
from fractions import Fraction as F
from itertools import count, islice
assert __debug__
R = F(11,10)
X = 11562
N = X**2
assert F(101,100)**9 < R
assert R**116 < 64000 and R**16 < 5
assert R**2 + R/X + F(1,N) < F(1211,1000)
assert N/F(2*N-1) < F(501,1000)
assert 75/F(1211,1000)-41*R-F(501,1000)>16
assert F(X,896000)-F(64,N*N)>F(1,100)
assert R*(1-F(1,90))*(1+F(98,900))-1-F(12762,90000)>F(6,100)
assert 10/F(1211,1000)-6*R-F(501,3000)>1
assert N>22**6 and 22**3>3*15**3

def prime(t):
    return t>=2 and all(t%i for i in range(2,isqrt(t)+1))

def test(n,mixed):
    P=list(islice((i for i in count(isqrt(n)+1) if prime(i)),81))
    Q=list(islice((i for i in count(n,-1) if prime(i)),81))
    assert (10*P[-1])**2 <= 121*n and 11*Q[-1]>10*n
    S=[2,3,5,7,11,13] if not mixed else [3,5,P[0],P[-1],Q[0],2147483647]
    assert all(map(prime,S)) and len(set(S))==6
    P=[i for i in P if i not in S][:75]
    Q=[i for i in Q if i not in S][:41]
    assert len(P)==75 and len(Q)==41 and P[-1]<Q[-1]
    A,B=prod(P),prod(Q)
    hi=(B-1)//A
    u=next(i for i in count(hi,-1) if gcd(i,prod(S))==1)
    w=F(A*u,B)
    assert 1-F(1,2*n)<w<1
    Y=w*prod(1+F(1,p*(p+1)) for p in P)/prod(1+F(1,q) for q in Q)
    c=n*(Y-1)
    assert c>16
    valid=sum(gcd(i,prod(S))==1 for i in range(hi-9999,hi+1))
    assert 2*n*A*(hi-9999)>(2*n-1)*B and valid>=10000//7-64
    print(n,S,'skips',hi-u,'floor certified c',int(c),'valid/10000',valid)
for n in [N,N+1,10**9+7]:
    for mixed in [False,True]:
        test(n,mixed)

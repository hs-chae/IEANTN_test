"""Exact integer witness checks; run without -O."""
from math import prod, isqrt, gcd
from fractions import Fraction as R
from itertools import islice

def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))

def run(n,h,S):
    assert n>=9968**2 and h>=1 and len(S)<=4*h and all(map(prime,S))
    P=list(islice((p for p in range(isqrt(n)+1,isqrt(121*n//100)+1)
                   if p not in S and prime(p)),30*h))
    D=list(islice((q for q in range(n,10*n//11,-1)
                   if q not in S and prime(q)),17*h))
    assert len(P)==30*h and len(D)==17*h and max(P)<min(D)
    A,B=prod(P),prod(D)
    lo=(B*(n-1)+n*A-1)//(n*A)
    hi=(B-1)//A
    # count admissible multipliers exactly
    def count(s,m):
        if not s:
            return hi//m-(lo-1)//m
        return count(s[1:],m)-count(s[1:],m*s[0])
    N=count(sorted(S),1)
    assert N*3200**h>=n**h
    t=hi
    while gcd(t,prod(S))!=1:
        t-=1
    assert lo<=t and (n-1)*B<=n*A*t<n*B
    bound=R(A*t,B)*prod(R(p*p+p+1,p*p+p) for p in P)*prod(R(q,q+1) for q in D)
    assert (bound-1)*n>4*h
    print(n,h,sorted(S),'t',t,'N',N,'floor gain*n',int((bound-1)*n))

assert 101**5<11*100**5//10 and 11**47<100*10**47
n=9968**2
p=next(i for i in range(9969,11000) if prime(i))
q=next(i for i in range(n,0,-1) if prime(i))
r=next(i for i in range(n+1,n+1000) if prime(i))
run(n,1,{3,p,q,r})
run(n+1,1,{2,3,5,7})
run(40000**2,6,{i for i in range(2,90) if prime(i)})

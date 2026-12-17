"""Exact compressed witnesses. Run without -O; inputs n,r,S as in uniform result."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import islice

def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))

def pools(n):
    x0 = isqrt(n)
    return (range(x0+1, isqrt(111**2*n//10000)+1),
            range(n, 100*n//111, -1))

def select(pool, S, k):
    return tuple(islice((p for p in pool if p not in S and prime(p)), k))

def witnesses(n, r, S):
    assert n >= 11562**2 and 8 <= r <= isqrt(n) and len(S) <= 2*r
    lo, hi = pools(n)
    ps, qs = select(lo,S,9*r), select(hi,S,5*r)
    assert len(ps)==9*r and len(qs)==5*r
    P,Q,H = prod(ps),prod(qs),prod(S)
    d = (Q-1)//P
    while d*P*n >= Q*(n-1):
        if gcd(H,d)==1:
            yield ps,qs,d
        d -= 1

def check(n,r,S,w):
    ps,qs,d = w
    assert len(set(ps))==len(ps)==9*r and len(set(qs))==len(qs)==5*r
    assert all(prime(p) and 10000*n < 10000*p*p <= 12321*n for p in ps)
    assert all(prime(q) and 100*n < 111*q <= 111*n for q in qs)
    P,Q = prod(ps),prod(qs)
    assert gcd(P*Q*d,prod(S))==1 and gcd(P,Q)==1
    size = F(P*d,Q)
    assert 1-F(1,n) <= size < 1
    count = F(Q,P*n*2**len(S))-2**len(S)
    assert count > 32**r
    ratio = size*prod(1+F(1,p*p+p) for p in ps)*prod(F(q,q+1) for q in qs)
    c = n*(ratio-1)
    assert c > F(8*r,5)
    return c

if __name__=='__main__':
    U = F(111,100)
    assert F(101,100)**10 < U and U**14 < 5
    assert F(81,100)*(U*U+U/10000)<1
    assert F(729,100)-(F(1,8)+F(555,100))*(1+F(9,10000))>F(8,5)
    assert F(11,100)-F(3862,90000)-F(2442,810000)>F(6,100)
    for n,r in [(11562**2,8),(11562**2+1,8),(50000**2-1,20)]:
        lo,hi = pools(n)
        for S in [{3,5,7,11,13,2147483647},set(select(lo,set(),2*r)),
                  set(select(hi,set(),2*r)),set(select(range(2,500),set(),2*r))]:
            assert all(prime(p) for p in S)
            W=list(islice(witnesses(n,r,S),32))
            assert len(set(W))==32
            c=min(check(n,r,S,w) for w in W)
            print(n,r,len(S),min(S),1000*c//1,W[0][-1])

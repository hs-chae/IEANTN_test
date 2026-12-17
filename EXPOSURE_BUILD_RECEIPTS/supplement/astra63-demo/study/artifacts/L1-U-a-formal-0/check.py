"""Exact finite checks; run without -O."""
from fractions import Fraction as F
from math import prod, isqrt, gcd
from bisect import bisect_right

assert __debug__
r, T, K = F(101, 100), 9968, 7
N = T*T

def check_bounds(a, b, h, c):
    u, v = (a+h+K-1)//K, (b+h+K-1)//K
    gain = a/(r**(2*u)+r**u/T+F(1,N)) - b*r**v - F(2,N)
    assert T >= r**(u+v) and gain > c
    # lower bound for count divided by n^3 at n=N (increasing thereafter)
    assert a%2 == 0 and b-a//2 >= 5
    count = N**(b-a//2-5)/r**(u*a+v*b)/(h+1)-F(2**h,N**3)
    assert count > 1
    print(a,b,h,'floor(1000 gain)',gain*1000//1,'count/N^3 floor', count//1)

def prime(x):
    return x >= 2 and all(x%d for d in range(2,isqrt(x)+1))

def finite_input():
    ps = [x for x in range(100001) if prime(x)]
    # Check each unit interval starting at j, including the endpoint j.
    def occupancy(j):
        return bisect_right(ps,101*j//100)-bisect_right(ps,j)
    print('min (count,j)', min((occupancy(j),j) for j in range(T,89694)))
    assert all(occupancy(j)>=7 for j in range(T,89694))
    print('at T-1:',occupancy(T-1))
    assert (1+F(1,11**3))**7 < r
    # e < 11/4 by bounding sum from 1/4! with ratio 1/5.
    assert F(8,3)+F(5,96)<F(11,4) and F(11,4)**11<89693

def example(n):
    lo = [p for p in range(isqrt(n)+1,isqrt(n)+3001) if prime(p)]
    hi = [q for q in range(n,n-3000,-1) if prime(q)]
    big = next(x for x in range(n+1,n+1000) if prime(x))
    for S in [lo[:2]+hi[:2], lo[:14], hi[:14],
              [2,3,5,7,11,13,17,19,23,29,31,37,41,big]]:
        P = [p for p in lo if p not in S][:56]
        Q = [q for q in hi if q not in S][:35]
        assert len(P)==56 and len(Q)==35 and len(set(S))==len(S)
        assert n<P[0]**2 and P[-1]**2<=n*r**20
        assert P[-1]<Q[-1] and Q[-1]*r**7>n>=Q[0]
        A,B = prod(P),prod(Q)
        t0 = t = (B-1)//A
        while gcd(t,prod(S))!=1:
            t-=1
        assert gcd(A*B*t,prod(S))==1
        ratio = F(A*t,B)
        assert 1-F(1,n*n)<ratio<1
        lower = ratio*prod(1+F(1,p*p+p) for p in P)*prod(F(q,q+1) for q in Q)
        assert lower > 1+F(8,n)
        print(n,len(S),'skipped',t0-t,'floor(n*(lower-1))',n*(lower-1)//1)

check_bounds(56,35,14,8)
finite_input()
for n in [N,N+1,10**8,10**8+50,10**9]:
    example(n)

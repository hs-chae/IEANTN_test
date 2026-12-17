"""Exact arithmetic smoke tests. Run python3 test.py (assertions enabled)."""
from fractions import Fraction as F
from math import prod, isqrt
from itertools import count, islice

def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))

def pool(n, down):
    return list(islice((p for p in count(n, -1 if down else 1)
                        if prime(p)), 81))

def ceil(q):
    return -(-q.numerator // q.denominator)

def check(n):
    P = pool(isqrt(n)+1, False)
    Q = pool(n, True)
    for S in (set([3,5,7,11,13,Q[0]]), set(P[:11]), set(Q[:11]),
              set([2,3,5,7,11,13,17,19,23,29,31])):
        U = [p for p in P if p not in S][:70]
        V = [p for p in Q if p not in S][:42]
        assert len(U)==70 and len(V)==42 and all(map(prime,S))
        assert n<U[0]**2 and 100*U[-1]**2<=121*n
        assert U[-1]<V[-1] and 107*V[-1]>100*n and V[0]<=n
        D = F(prod(V),prod(U))
        lo = D * (1-F(7,4*n))
        terms = [1]
        for s in S:
            terms += [-d*s for d in terms]
        M = sum((1 if d>0 else -1)*(ceil(D/abs(d))-ceil(lo/abs(d)))
                for d in terms)
        assert M>n**5
        t = ceil(lo)
        while any(t%s==0 for s in S):
            t += 1
        assert lo<=t<D
        gain = prod(1+F(1,p*p+p) for p in U)*prod(F(q,q+1) for q in V)
        assert (lo/D)*gain>1+F(21,2*n)
        print(n, len(S), min(S), t-ceil(lo), M//n**5,
              int(n*((t/D)*gain-1)))

assert F(101,100)**9<=F(110,100) and F(101,100)**6<=F(107,100)
assert F(110,100)**10*F(107,100)**6<4
for n in (11562**2, 11563**2-1, 15000**2+17):
    check(n)

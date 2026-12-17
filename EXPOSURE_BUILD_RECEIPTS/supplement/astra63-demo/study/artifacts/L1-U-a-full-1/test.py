from fractions import Fraction as F
from itertools import combinations
from math import prod, isqrt
from collections import Counter

def factors(t):
    p = 2
    while p*p <= t:
        while t%p == 0:
            yield p
            t //= p
        p += 1
    if t > 1:
        yield t

def pool(lo):
    out = []
    for t in range(int(lo)+1, int(lo*R)+1):
        if next(factors(t)) == t:
            out.append(t)
            if len(out)==7:
                return set(out)
    raise ValueError

def sigma(p,k):
    return (p**(k+1)-1)//(p-1)

def check(S,B,d,c,target):
    seen = set()
    forbid = S if d==9 else S|U|V
    for I in combinations(sorted(U-S),3):
        for J in combinations(sorted(V-S),3):
            P,Q = prod(I),prod(J)
            top = (Q-1)//(B*P)
            for a in range(top,top-d,-1):
                if any(a%p==0 for p in forbid):
                    continue
                mL = F(B*P*a,Q)
                assert 0 < mL < 1 and mL not in seen
                seen.add(mL)
                delta = Counter(factors(B*a))
                delta.update(I)
                delta.subtract(J)
                assert all(delta[s]==0 for s in S)
                ratio = F(1)
                for p,e in delta.items():
                    k = 0
                    while p**(k+1)<=n:
                        k += 1
                    assert k+e >= 0
                    ratio *= F(sigma(p,k+e),sigma(p,k))
                assert ratio > 1+c/n
                if len(seen)==target:
                    return len(seen)
    raise ValueError

T,R = 9968,F(101,100)
n = T*T
U,V = pool(T),pool(n/R)
print(n,sorted(U),sorted(V))
for B,d,c,target in [(16,9,F(36,100),1),(8,100,F(26,100),245)]:
    A = 3/(R**2+R/T)+(1-F(1,B))/2
    H = B*d*R**6/T+3*R
    print(A,H,A-H-A*H/n)
    assert A-H-A*H/n > c
    for S in [{3,5,7,11}, set(sorted(U)[:4]), set(sorted(V)[:4]),
              {3,min(U),max(V),1000000007}]:
        print(sorted(S),check(S,B,d,c,target))

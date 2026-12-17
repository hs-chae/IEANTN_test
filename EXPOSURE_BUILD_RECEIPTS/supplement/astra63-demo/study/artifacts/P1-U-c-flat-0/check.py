"""Exact arithmetic cross-checks. Run with /usr/bin/python3 check.py."""
from math import comb, factorial

def square(a,n):
    return sum(v*a[n-i] for i,v in enumerate(a) if 0 <= n-i < len(a))

p = [factorial(i) for i in range(5)]
def shift(a,n,k):
    return sum(v*comb(k,n-i) for i,v in enumerate(a) if i<=n)

q = [sum(v*comb(5-i,n-i) for i,v in enumerate(p+[406]) if i<=n)
     for n in range(6)]
N = [shift(p+[-166],n,11)-square(q,n) for n in range(17)]
assert N[:4] == [0]*4
print(N[4:])
def D(s):
    return sum(v*s**(5-i) for i,v in enumerate(p))
h,k = 3400,3401
for r in (0,550,624,625):
    l,rem = divmod(10**6*(k**11*(D(h)-166-r)-h**6*(D(k)+406+r)**2),h**6*k**6)
    assert rem
    print(r,l,l+1)
g=p+[120,720]
for n in range(7):
    print(n,shift(g,n,n),square(g,n))

"""Run with python3, assertions enabled. No external packages."""
from math import prod, isqrt
from fractions import Fraction as F

def sieve(n):
    a = bytearray([1])*(n+1)
    a[:2] = b'\0\0'
    for d in range(2,isqrt(n)+1):
        if a[d]:
            a[d*d::d] = bytes(1+(n-d*d)//d)
    return [i for i in range(2,n+1) if a[i]]

pr=sieve(101000)
for i,p in enumerate(pr):
    if 9968 <= p <= 100000 or p < 9968 < pr[i+1]:
        assert 100*pr[i+7] <= 101*max(p,9968)
print("finite occupancy OK")

def top(n):
    for t in range(n,n-50000,-1):
        if all(t%p for p in pr if p*p<=t):
            yield t

def check(n):
    assert n<=101000**2
    low=[p for p in pr if p*p>n][:84]
    high=[]
    for q in top(n):
        high.append(q)
        if len(high)==49:
            break
    assert len(low)==84 and len(high)==49 and high[-1]>low[-1]
    for S in [{2,3,5,7},set(low[:4]),set(high[:4]),
              {low[0],high[0],3,1000000007}]:
        ps=[p for p in low if p not in S][:80]
        qs=[p for p in high if p not in S][:45]
        X=F(prod(qs),prod(ps))
        assert X>60*n**4
        for j in [1,n*n,n**3]:
            left=X*(1-F(j,n**4))
            a=int(left)+1
            u=next(t for t in range(a,a+60) if all(t%s for s in S))
            R=u/X
            assert 1-F(j,n**4)<R<1-F(j-1,n**4)
            # exact lower ratio ignoring u in normalized divisor sum
            for e in ([1,2] if j<=n*n else [1]):
                gain=prod(1+F(1,p**e*(1+p**e)) for p in ps)
                keep=prod(F(q**e,q**e+1) for q in qs)
                assert R**e*gain*keep>1+(F(15,n) if e==1 else F(1,2*n*n))
    print(n,"OK")
for n in [9968**2, 9973**2,100000007]:
    check(n)

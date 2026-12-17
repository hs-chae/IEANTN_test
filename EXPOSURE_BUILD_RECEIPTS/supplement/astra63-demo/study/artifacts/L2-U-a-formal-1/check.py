"""Run with /usr/bin/python3, assertions enabled."""
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError("assertions required")
R = F(101,100)
u,a,b=F(1),F(0),F(0)
for k in range(1,4465):
    u*=R
    if 2<=k<=27: a+=9*11562/(11563*u*u)
    if 2<=k<=15: b+=9*u
assert 100*a>17729 and 100*b<13724 and u<10**20
assert R**42<10**4
assert 9*(sum(range(2,28))+sum(range(2,16)))==4464
assert 17729*13724+2*10000<25000*10000
print("floors of 10^6 times A,B and floor of R^4464:",
      int(a*10**6),int(b*10**6),int(u))

from math import isqrt,prod

# Deterministic primality by trial division
def prime(v):
    return v>=2 and all(v%d for d in range(2,isqrt(v)+1))

def blocks(n,upper):
    # Return the first nine primes per half-open block, exactly.
    rows=[]
    for k in range(1,1+(15 if upper else 27)):
        if upper:
            lo,hi=int(n/R**k),int(n/R**(k-1))
        else:
            lo,hi=(isqrt(int(n*R**(2*j))) for j in (k-1,k))
        row=[]
        for v in range(lo+1,hi+1):
            if prime(v):
                row.append(v)
                if len(row)==9: break
        assert len(row)==9
        rows+=row
    assert len(rows)==len(set(rows))
    return rows

def test(n):
    ps,qs=blocks(n,False),blocks(n,True)
    assert max(ps)<min(qs)
    for case,S in enumerate([set(),set(ps[:9]),set(qs[:9]),
            {2,3,5,7,11,13,17,19,23}, {3,5,ps[0],qs[0],ps[-1],2147483647}]):
        assert all(prime(s) for s in S)
        p=[v for v in ps if v not in S][:234]
        q=[v for v in qs if v not in S][:126]
        assert len(p)==234 and len(q)==126
        assert all(v*v>n>=v for v in p+q)
        P,Q=prod(p),prod(q)
        last=(Q-1)//P
        t=last
        while t>0 and any(t%s==0 for s in S): t-=1
        assert t>0 and all(t%s for s in S)
        assert (n*n-1)*Q<=n*n*P*t<n*n*Q
        assert Q>n**6*P
        # certified lower bound for sigma ratio ignoring extra F gain at t
        num=P*t*prod(v*v+v+1 for v in p)*prod(q)
        den=Q*prod(v*(v+1) for v in p)*prod(v+1 for v in q)
        assert n*num>(n+40)*den
        print(n,case,last-t,n*(num-den)//den)
for N in [11562**2,11562**2+1,11600**2-1,89693**2]:
    test(N)

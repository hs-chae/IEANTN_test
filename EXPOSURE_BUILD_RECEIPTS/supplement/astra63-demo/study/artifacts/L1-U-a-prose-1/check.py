"""Integer and rational checks of the exchange. Run without -O."""
from fractions import Fraction as F
from math import prod, isqrt
assert __debug__

B = F(1063,1000)
N = 9968**2
assert F(101,100)**6 < B and B*B < 9968 and B**52 < 32
assert B*B+B/9968 < F(1132,1000) < 1/F(88,100)
assert (20*B+1)*32*F(88,100) < F(9,10)*N
assert (F(1,32768)-F(1,100000))*N**3 > 1024

def prime(x):
    return x >= 2 and all(x%i for i in range(2,isqrt(x)+1))

def scan(start, step):
    while True:
        if prime(start):
            yield start
        start += step

def run(n,small,low,high):
    # Protect small primes, then the first low and last high band primes.
    S=set(small)
    assert all(prime(x) for x in S)
    qs=scan(isqrt(n)+1,1)
    ps=scan(n,-1)
    S.update(next(qs) for _ in range(low))
    S.update(next(ps) for _ in range(high))
    assert len(S)<=10
    q=[next(qs) for _ in range(32)]
    p=[next(ps) for _ in range(20)]
    assert len(set(q+p)-S)==52
    assert all(n<x*x<=B*B*n for x in q)
    assert all(n/B<x<=n for x in p)
    Q,P=prod(q),prod(p)
    t=(P-1)//Q
    while any(t%s==0 for s in S):
        t-=1
    assert 0 < (n-1)*P <= n*t*Q < n*P
    ratio=F(t*Q,P)*prod(F(x,x+1) for x in p)*prod(
        1+F(1,x*x+x) for x in q)
    gain=n*(ratio-1)
    assert gain>5
    print(n,sorted(S),t,1000*gain//1)

run(N,[],10,0)
run(N,[2,3,5,7,11,13],2,2)
run(N+1,[3,5,7,11],0,0)
run(10**9,[],0,10)

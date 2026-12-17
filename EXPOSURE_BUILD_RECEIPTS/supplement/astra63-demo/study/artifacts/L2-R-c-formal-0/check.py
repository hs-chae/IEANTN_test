"""Run with /usr/bin/python3 check.py (assertions enabled)."""
from math import prod, isqrt, gcd
from fractions import Fraction as F
from bisect import bisect_right

if not __debug__:
    raise RuntimeError("assertions required")
r = F(101,100)
T = 11562
N = T*T
A, B = r**12, r**7
aa, bb = F(1127,1000), F(1073,1000)
assert 12*9 >= 108 and 7*9 >= 62
assert A < aa and B < bb and aa*bb < T
assert aa**100 * bb**54 < 10**7 and N > 10**8
assert 100/(aa**2+aa/T) > F(787,10)
assert 54*bb < 58 and 787*581 < 60*N
print('benchmark bounds OK')

# Weaker input: K=2, same r,T,s; H=floor(n/100), c=1
A2, B2 = r**11, r**8
assert 11*2 >= 16+6 and 8*2 >= 10+6 and A2*B2 < T
assert A2**16 * B2**10 < 20
assert 16/(A2**2+A2/T) > F(128,10)
assert 10*B2 < 11 and 128*112 < 60*N
print('weaker input bounds OK')

limit = 101000
sieve = bytearray([1])*(limit+1)
for i in range(2,isqrt(limit)+1):
    if sieve[i]:
        for j in range(i*i,limit+1,i):
            sieve[j] = 0
primes = [i for i in range(2,limit+1) if sieve[i]]
def count(y):
    return bisect_right(primes,101*y//100)-bisect_right(primes,y)
assert all(count(y)>=9 for y in [T]+[p for p in primes if T<p<=100000])
print('finite real occupancy OK')

def prime(k):
    assert 2 <= k <= limit**2
    for p in primes:
        if p*p > k: break
        if k%p == 0: return False
    return True

def take(n,S):
    def get(seq, size):
        picked = []
        for i in seq:
            if i not in S and prime(i):
                picked.append(i)
                if len(picked)==size: return picked
        raise ValueError
    lo = get(range(isqrt(n)+1,n+1),100)
    hi = get(range(n,isqrt(n),-1),54)
    assert max(lo)**2 <= A*A*n and min(hi)*B > n and max(lo)<min(hi)
    return lo,hi

def test(n,S,overlap=False):
    assert len(S)<=6 and all(prime(p) for p in S)
    lo,hi = take(n,S)
    P,Q = prod(lo),prod(hi)
    step = hi[0] if overlap else 1
    d = (Q-1)//(P*step)*step
    while gcd(d,prod(S))!=1:
        d -= step
    assert 0 < Q-P*d <= P*n*n and d>0
    assert not overlap or gcd(d,Q)>1
    ratio = (F(d*P,Q)*prod(1+F(1,p*p+p) for p in lo)
             *prod(F(q,q+1) for q in hi))
    gain = n*(ratio-1)
    assert gain>20
    print(n, 'forced overlap', overlap, 'floor of certified gain', gain//1)

lo,hi = take(N,set())
test(N,set(lo[:6]))
test(N,set(hi[:6]))
test(N+1,{2,3,5,7,11,13},True)
test(N+1000,{3,5,7,11,13,1000000007})

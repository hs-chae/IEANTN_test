"""Exact parameter checks and witness tests. Run with python3 check.py."""
from fractions import Fraction as F
from math import prod, isqrt
from itertools import count

def transfer(K, T, r, s, a, b, delta):
    assert K>=1 and T>=2 and r>1 and s>=0 and min(a,b)>0 and 0<delta<=1
    def d(i):
        return (i+s+K-1)//K
    D = 2*b-a-2
    assert D>=0 and r**(d(a)+d(b))<T
    H = sum(d(i+1) for l in (a,b) for i in range(l))
    g = sum(r**(-2*d(i+1)) for i in range(a))-sum(r**d(i+1) for i in range(b))
    C = g - F(2,T)*sum(r**(-2*d(i+1)) for i in range(a))-2*delta
    M = delta*T**D/((s+1)*r**H)-2**s
    return H, g, C, M

r = F(101,100)
for s,a,b,h,w,c,m in [(4,180,94,3238,36280,36,10**8),
                      (30,150,80,3165,22160,21,10**15),
                      (60,130,72,3409,7760,7,10**30),
                      (80,130,72,3986,360,F(1,10),10**27)]:
    H,g,C,M = transfer(7,9968,r,s,a,b,F(1,10))
    assert H==h and g*1000>w and C>c and M>m
    assert (a+s+6)//7+(b+s+6)//7<=60 and r**60<2
    print('s, H, floor(1000g), floor(1000C), floor(M):',s,H,g*1000//1,C*1000//1,M//1)

def prime(k):
    return k>=2 and all(k%i for i in range(2,isqrt(k)+1))

def pick(start, step, S, length):
    out = []
    for k in count(start, step):
        if k not in S and prime(k):
            out.append(k)
            if len(out)==length:
                return out
        if k<2:
            raise ValueError('not enough primes')

def test(n, S):
    assert len(S)<=4 and all(prime(k) for k in S)
    x = isqrt(n)
    ps = pick(x+1,1,S,180)
    qs = pick(n,-1,S,94)
    assert x<min(ps)<=max(ps)<min(qs)<=max(qs)<=n
    P,Q = prod(ps),prod(qs)
    t = (Q-1)//P
    while any(t%k==0 for k in S):
        t -= 1
    assert (10*n-1)*Q<=10*n*P*t<10*n*Q
    # m = L * P * t / Q. Lower bound ignoring any F gains from t.
    R = F(P*t,Q)*prod(F(p*p+p+1,p*p+p) for p in ps)*prod(F(q,q+1) for q in qs)
    assert R>1+F(36,n)
    print('n, S, p range, q range, t, floor(n*(R-1)):',
          n,sorted(S),(min(ps),max(ps)),(min(qs),max(qs)),t,(R-1)*n//1)

n = 9968**2
test(n, {3,5,7,11})
test(n, set(pick(9969,1,{},2)+pick(n,-1,{},2)))
test(n+1, {2,3,5,1000000007})

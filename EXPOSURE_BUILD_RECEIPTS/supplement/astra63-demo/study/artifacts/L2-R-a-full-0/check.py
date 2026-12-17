"""Exact arithmetic test of the exchange bound. Python 3.8+, no -O."""
from fractions import Fraction as R
from math import prod, isqrt
from functools import lru_cache
T=11562
r=R(101,100)
@lru_cache(None)
def prime(a):
    return a>=2 and all(a%i for i in range(2,isqrt(a)+1))
Z=[a for a in range(72) if prime(a)]
def bound(odd,j,k=9):
    # First j eligible primes protected
    W=Z[:odd]+Z[j+odd:j+14]
    D=prod(W)*32**odd
    U=sum(R(p-1,p*p) for p in W)+odd*R(31,128)
    assert U > (R('.8216') if odd else R('.3848'))+R('.04')*(6-j)
    assert D < (70000 if odd else 18600)*10**18
    def g(a):
        return 1/(a*(a+R(1,T)))
    scores=[]
    for i in range(7-j):
        # i protected in low first interval; charge remaining to high
        a=min(k, max(0, k-9+i))
        b=min(k, max(0, k-9+(6-j-i)))
        assert k<=9
        G=U+(k-a)*g(r)+a*g(r*r)
        F=(k-b)*r+b*r*r+1024*D*r**(4*k)/T**(k-2)
        scores.append(G-F-G*F/T**2)
    return min(scores)
def floor6(a):
    return (a*10**6).__floor__()
for odd in [0,1]:
    scores=[bound(odd,j) for j in range(7)]
    print("odd",odd,"bounds (millionths)",list(map(floor6,scores)))
    assert min(scores)>R(54 if odd else 11,100)
assert prod(1-R(1,p) for p in Z[:6])>R('.19')

# Instantiate the multiplier m/L at the boundary without forming L.
n=T*T
def pick(xs):
    w=[]
    for p in xs:
        if prime(p): w.append(p)
        if len(w)==9: return w
    raise ValueError
P=prod(pick(range(T+1,int(T*r)+1)))
Q=prod(pick(range(n,int(n/r),-1)))
for odd in [0,1]:
    S=Z[odd:6+odd]
    D=prod(Z[:odd]+Z[6+odd:])*32**odd
    t=Q//(D*P)
    while any(t%s==0 for s in S): t-=1
    assert 0<Q-D*P*t<=1024*D*P
    print(S,"D P Q t",D,P,Q,t)

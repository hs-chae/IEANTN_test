"""Exact rational checks. Run without -O."""
from fractions import Fraction as Q
from math import factorial as fact
from functools import lru_cache

@lru_cache(None)
def base(N,t):
    v=0
    for j in range(N+1):
        v=v*t+(0 if j==5 else fact(j))
    return Q(v,t**N)

def h(N,a,b,t=3401):
    p=base(N,t-1)+Q(a,(t-1)**5)
    q=base(N,t)+Q(b,t**5)
    return t**4*(Q(t,t-1)*p-q*q)

def check(name,v,n):
    assert n < v*10**6 < n+1
    print(name,n)

def L(B,t=3401):
    return h(5,-166-B,406+B,t)

def R(B):
    return h(800,120-B,120+B)

def run():
    assert __debug__
    z=Q(1,3401)
    assert 517*z*(2-3*z)/(1-3*z)**2<1
    assert 720*z/(1-z)**8*Q(40,9)<2
    for B,n in [(550,266182),(624,200856),(625,199973),
                (851,463),(852,-419),(-22,771135)]:
        check(('L',B),L(B),n)
    check(('L',1500,30000),L(1500,30000),821851)
    E=Q(2718,1000)
    assert sum(Q(1,fact(k)) for k in range(7))>E
    assert 2*3400**7*10**713<E**1700
    assert 3*3400**6*10**750<E**1800
    assert 3*fact(801)*10**800<3400**796
    for B,n in [(550,518596),(910,200793),(911,199911),
                (1137,401),(1138,-482)]:
        check(('R',B),R(B),n)
    for target in [Q(1,5),Q(0)]:
        lo,hi=550*10**18,1500*10**18
        while hi-lo>1:
            m=(lo+hi)//2
            if R(Q(m,10**18))>target:
                lo=m
            else:
                hi=m
        delta=Q(1,10**713)
        assert R(Q(lo,10**18)+delta)>target>R(Q(hi,10**18)-delta)
        print(target,lo,hi)
if __name__=='__main__':
    run()

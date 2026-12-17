"""Run with /usr/bin/python3 check.py, assertions enabled."""
from fractions import Fraction as F
from math import prod, isqrt

T = 9968
B, C, H = F(6,5), F(28,25), F(101,100)
N = 99000000
assert T*T > N and T > B*C
assert H**18 < B and H**11 < C
assert 7*18 >= 116+10 and 7*11 >= 62+10
assert B**116*C**62 < 18*10**11
assert F(N*N,44*18*10**11)-F(1024,N) > 100
assert 1+F(1,T)+F(1,T*T) < F(1001,1000)
assert F(N,4*N-1) < F(26,100)
assert 116/(B*B*F(1001,1000))-62*C-F(26,100) > 10
assert F(3,2)**7 > 2**4
assert B*B*C < F(162,100) < F(105,100)**10
assert F(2,5)**10*B*T > 1
R = F(105,100)*F(7,4)
assert max(F(105,100)*F(156,100), F(162,100)*F(1001,1000)) < R
assert 116-62*R > 2 and 2/(3*B*B)-F(26,100) > F(1,5)
print("constants OK")

def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))

def take(start, step, bound, count):
    out = []
    for p in range(start,bound,step):
        if prime(p):
            out.append(p)
            if len(out)==count:
                return out
    raise AssertionError("empty block")

def test(n):
    P0=take(isqrt(n)+1,1,isqrt(144*n//100)+1,126)
    Q0=take(n,-1,25*n//28,72)
    S=[2,3,5,7]+P0[:3]+Q0[:3]
    A=P0[3:119]
    Z=Q0[3:65]
    assert not (set(S)&(set(A)|set(Z))) and min(Z)>max(A)
    X=F(prod(Z),prod(A))
    b=(X.numerator-1)//X.denominator
    while any(b%s==0 for s in S):
        b-=1
    assert X*(1-F(1,4*n))<=b<X
    lower=(b/X)*prod(1+F(1,p*(p+1)) for p in A)*prod(F(q,q+1) for q in Z)
    assert lower>1+F(10,n)
    print("n =",n,"b =",b,"floor(n*(lower-1)) =",int(n*(lower-1)))

for n in [T*T, T*T+1, 10007**2, 10**9]:
    test(n)

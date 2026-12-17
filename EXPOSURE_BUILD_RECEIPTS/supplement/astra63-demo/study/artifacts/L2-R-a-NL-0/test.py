"""Exact checks. Run with python3 test.py, assertions enabled."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from bisect import bisect_right
assert __debug__
T = 11562
r = F(101,100)

def check(x,h,i,j,K,a,d):
    # x integer lower endpoint for sqrt(n), a even
    assert x>=T and min(h,i,j,K,a,d)>=0 and a%2==0
    B,D=r**i,r**j
    assert B*D<=x and i*K>=a+h and j*K>=d+h
    assert d-a//2>=1
    c=a/(B**2+B/x+F(1,x*x))-d*D-2
    count=(x*x)**(d-a//2-1)//(D**d*B**a*4**h)
    return c,count

c,k=check(T,6,7,5,9,56,30)
assert c>15 and k>=148
assert r**14+r**7/T+F(1,T*T)<F(115,100)
assert 56/F(115,100)-30*r**5-2>15
assert T*T>148*4096*r**542
print('benchmark floor(c), multiplicity',int(c),k)
# growing version polynomial, affine inequalities at endpoint and slope
assert 20000*9**2-162240*9-80064>0
assert F(18,10)/F(122,100)-F(14,10)>(2+1/F(122,100))/44
assert F(117,100)-F(7,10)>F(18,44)
def primes(N):
    a=bytearray([1])*(N+1)
    for p in range(2,isqrt(N)+1):
        if a[p]:
            for j in range(p*p,N+1,p):
                a[j]=0
    return [i for i in range(2,N+1) if a[i]]
ps=primes(100000)
# Verify real occupancy to Dusart endpoint
count,y=min((bisect_right(ps,101*y//100)-bisect_right(ps,y),y)
            for y in range(T,89694))
assert count>=9
assert F(272,100)**10<89693 and F(1001,1000)**9<r
print('minimum occupancy, first integer attaining',count,y)

def prime(p):
    assert 2<=p<=ps[-1]**2
    return all(p%q for q in ps if q*q<=p)
def trial(n):
    x=isqrt(n)
    P0=[p for p in ps if x<p and p*p<=n*r**14]
    Q0=[]
    for q in range(n,n//(r**5),-1):
        if prime(q):
            Q0.append(q)
            if len(Q0)==36: break
    S=[2,3,P0[0],P0[1],Q0[0],1000000007]
    assert all(prime(s) for s in S) and len(set(S))==6
    P,Q=P0[2:58],Q0[1:31]
    assert len(P)==56 and len(Q)==30 and max(P)<min(Q)
    R=F(prod(Q),prod(P))
    f=prod(F(p*p+p+1,p*p+p) for p in P)*prod(F(q,q+1) for q in Q)
    gains=[]
    for i in range(32):
        b=(R.numerator-1)//R.denominator-i*4096
        while gcd(b,prod(S))!=1:
            b-=1
        assert R-(i+1)*4096<=b<R-i*4096
        assert R*(1-F(1,n))<=b<R
        gains.append(n*(f*b/R-1))
    assert min(gains)>14
    print(n, S, 'floor minimum certified c over 32',int(min(gains)))
for n in (T*T,T*T+1,20000**2-1):
    trial(n)

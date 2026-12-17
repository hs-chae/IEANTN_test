"""Run with /usr/bin/python3 check.py; no floats or external modules."""
from fractions import Fraction as F
from math import isqrt, prod
from bisect import bisect_right

T = 11562
N = 10**8
b = F(101,100)
A,B = b**11,b**6
assert T*T>N and A*B<10**4 and 90+6<=11*9 and 48+6<=6*9
assert A<F(1116,1000) and A*A<F(1245,1000) and B<F(1062,1000)
assert A*A+A/10000+F(1,N)<F(5,4)
assert A**90*B**48<10**6 and F(100*N,7)-64>10*N
assert F(N,N-1)<F(1001,1000)
assert 90*F(4,5)-48*F(1062,1000)-F(1001,1000)>20
print("uniform inequalities OK")
assert F(11,4)**11<89693 and (1+F(1,11**3))**9<b
def sieve(n):
    ok=bytearray([1])*(n+1)
    ok[:2]=bytes(2)
    for i in range(2,isqrt(n)+1):
        if ok[i]:
            for j in range(i*i,n+1,i):
                ok[j]=0
    return [i for i in range(n+1) if ok[i]]
pr=sieve(100000)
assert 89693*101//100<=pr[-1]
worst=min((bisect_right(pr,101*k//100)-bisect_right(pr,k),k)
          for k in range(T,89693))
assert worst[0]>=9
print("minimum (count, integer start) below join:",worst)

# Test actual exchanges. P,Q are represented as lists of primes.
def test(n,mode):
    x=isqrt(n)
    assert x<=pr[-1]
    def prime(t):
        assert 1<t<=n
        for p in pr:
            if p*p>t: break
            if t%p==0: return False
        return True
    ps=[p for p in pr if x<p and p*p<=A*A*n]
    qs=[]
    for i in range(n,int(n/B),-1):
        if prime(i): qs.append(i)
        if len(qs)==54: break
    S=[[3,5,7,11,13,17],[2,3,5,7,11,13],ps[:3]+qs[:3],
       [2,ps[0],qs[0],1009,1013,1000000007]][mode]
    P=[p for p in ps if p not in S][:90]
    Q=[q for q in qs if q not in S][:48]
    assert len(P)==90 and len(Q)==48 and max(P)<min(Q)
    X=F(prod(Q),prod(P))
    lo=X*F(n-1,n)
    a=-(-lo.numerator//lo.denominator)
    while any(a%s==0 for s in S): a+=1
    assert lo<=a<X
    lb=(a/X)*prod(1+F(1,p*p+p) for p in P)*prod(F(q,q+1) for q in Q)
    assert n*(lb-1)>20
    print("n,mode,a,floor(n*(lower bound-1)):",n,mode,a,int(n*(lb-1)))
for n in [T*T,T*T+1,200000003,999999937]:
    for j in range(4): test(n,j)

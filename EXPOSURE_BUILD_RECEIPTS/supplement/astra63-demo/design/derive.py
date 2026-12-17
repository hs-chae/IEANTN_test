"""Exact rational certification of new benchmark inputs. Python >=3.10"""
from fractions import Fraction as F
from math import isqrt, factorial, prod
def need(p):
    if not p: raise ValueError("numerical input did not pass")
def verify():
    # Sieve all possible left endpoints and check the worst points (primes).
    n=100000
    a=[True]*(n+1)
    for i in range(2,isqrt(n)+1):
        for j in range(i*i,n+1,i):a[j]=False
    P=[i for i in range(2,n+1) if a[i]]
    need(sum(F(11**i,factorial(i)) for i in range(81))+2*F(11**81,factorial(81))<89693)
    for k in (7,9):
        need(F(1332,1331)**k < F(101,100))
        bad=[p for i,p in enumerate(P) if p<=89693 and 100*P[i+k]>101*p]
        p=bad[-1];q=P[P.index(p)+k];T=(100*q+100)//101
        need(T>p and T<=89693)
        print('L',k,p,q,T)
    # Rational upper bound with rounded-down sqrt in exponential
    for t,m,M in [(3400,-166,406),(4096,112,129)]:
        w=isqrt(t*10**12)
        z=F(8476,10000)*F(w,10**6)
        b=F(92211,10000)*t**6*F(w+1,10**6)/sum(z**i/factorial(i) for i in range(180))
        need(F(10**10)*t**6 < F(t**24,factorial(24))/1000)
        need(120-b-F(1,1000)>m and 120+b+F(1440,t)+F(1,1000)<M)
        print('R',t,m,M,(b*10**6).__ceil__())
if __name__=='__main__':verify()

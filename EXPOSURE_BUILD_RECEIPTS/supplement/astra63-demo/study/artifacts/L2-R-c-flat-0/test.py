from math import prod, isqrt
from fractions import Fraction as F

def primes(start,step):
    while True:
        if start>=2 and all(start%i for i in range(2,isqrt(start)+1)):
            yield start
        start+=step

def run(n,h,s):
    a=primes(isqrt(115**2*n//100**2),-1)
    d=primes(n*100//108+1,1)
    S={next(a),next(d),next(primes(n+1,1))}
    z=primes(2,1)
    while len(S)<s:
        S.add(next(z))
    A=[next(a) for _ in range(10*h)]
    D=[next(d) for _ in range(6*h)]
    assert all(n<p*p and 100**2*p*p<=115**2*n for p in A)
    assert all(n*100<108*q and q<=n for q in D)
    assert S.isdisjoint(A+D) and len(set(A+D))==16*h
    P,Q=prod(A),prod(D)
    k=(Q-1)//P
    while not all(k%p for p in S):
        k-=1
    assert 0<(n-1)*Q<=n*k*P<n*Q
    R=F(k*P,Q)*prod(1+F(1,p*p+p) for p in A)*prod(F(q,q+1) for q in D)
    assert n*(R-1)>F(4*h,5)
    print(n,h,s,k.bit_length(),int(1000*n*(R-1)))
run(11562**2,9,6)
run(10000**2,9,36)
run(11562**2+1,10,40)

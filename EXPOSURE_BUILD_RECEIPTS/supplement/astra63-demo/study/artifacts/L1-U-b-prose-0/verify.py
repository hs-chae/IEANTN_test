"""Exact rational constants and compact witnesses for the two-band rule."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import combinations

T = 9968
A, B = F('1.15'), F('.92')

def margins():
    assert F('1.01')**13 < A and B*F('1.01')**8 < 1
    assert 10/(A*(A+F(1,T))) > F('7.56')
    assert 6/B < F('6.522')
    assert F('7.56') - F('6.532')*(1+F(10,T)) > 1
    assert B**6/A**10 > F(1,8)
    assert T > 99**2 and 99**8 > 200*16**8
    assert F('2.72')**9 < T < F('2.71')**9*F('1.3')
    assert T > 132*8*F('9.3')
    err = F('.029')
    assert F('20.83')/9**3 < err
    assert (A-1-err*(A+1))*132 > 11*F('1.02')
    assert (1-B-err*(1+B))*T*132 > 14

def prime(p):
    return p >= 2 and all(p%i for i in range(2,isqrt(p)+1))

def first(start, k, avoid):
    out = []
    while len(out)<k:
        start += 1
        if start not in avoid and prime(start):
            out.append(start)
    return out

def witness(n, S, b):
    assert n>=T*T and 8<=b<=isqrt(n)
    assert len(S)<=b and all(map(prime,S))
    ps = first(isqrt(n),10*b,S)
    qs = first(int(B*n),6*b,S)
    assert ps[-1]**2 <= A*A*n and qs[-1]<=n
    P,Q = prod(ps),prod(qs)
    assert gcd(P*Q,prod(S))==1
    lo = (100*n-b)*Q//(100*n*P)+1
    hi = (Q-1)//P
    count = 0
    for j in range(len(S)+1):
        for sub in combinations(S,j):
            r=prod(sub)
            count += (-1)**j*(hi//r-(lo-1)//r)
    assert count>0 and count**2>n**b
    u=hi
    while u>=lo and gcd(u,prod(S))!=1:
        u-=1
    assert u>=lo
    size=F(u*P,Q)
    assert 1-F(b,100*n)<size<1
    ratio = prod(1+F(1,p*(p+1)) for p in ps)*prod(F(q,q+1) for q in qs)
    scaled=n*(ratio*size-1)
    assert scaled>b
    print(n, sorted(S), b, 'count',count,'u',u,'gain_floor',int(scaled))

if __name__=='__main__':
    margins()
    n=T*T
    witness(n,{3,5,7,11},8)
    witness(n+1,{2,3,5,7,11,13,17,19},8)
    m=20000**2+31
    excluded=first(isqrt(m),4,set())+first(int(B*m),4,set())
    witness(m,set(excluded+[2,3,1000000007]),15)

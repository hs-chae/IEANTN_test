"""Run with /usr/bin/python3 check.py (assertions enabled)."""
from fractions import Fraction as F
from math import isqrt, prod, gcd

T, N, b = 11562, 10**8, F(101,100)
rows = [(6,14,8,F('1.15'),F('1.083'),120,65,3,20,100),
        (60,14,12,F('1.15'),F('1.13'),66,42,8,2,1000)]

def constants(row):
    h,a,d,A,B,u,v,j,c,k = row
    assert T*T>N and A*B<T and b**a<A and b**d<B
    assert u<=9*a-h and v<=9*d-h
    e=v-u//2-j
    assert u%2==0 and e>=0 and A**u*B**v<N**e
    assert A*A+A/T+F(1,N)<F('1.323')
    margin=u/F('1.323')-v*B-c
    assert margin>F(1,8)>F(N,10*N-1)
    assert (F(1,10*(h+1))-F(1,k))*N**(j-1)>=2**h
    print(h, 'margin before rounding >', margin)

def primes(start,step):
    p=start
    while p>=2:
        if all(p%i for i in range(2,isqrt(p)+1)):
            yield p
        p+=step

def witness(n,S,row):
    h,a,d,A,B,u,v,j,c,k=row
    assert n>=T*T and len(S)<=h
    small=(p for p in primes(isqrt(n)+1,1) if p not in S)
    large=(q for q in primes(n,-1) if q not in S)
    U=[next(small) for _ in range(u)]
    V=[next(large) for _ in range(v)]
    assert U[-1]**2<=A*A*n and V[-1]*B>n
    P,Q=prod(U),prod(V)
    r=(Q-1)//P
    while gcd(prod(S),r)!=1:
        r-=1
    assert r>0 and 0<10*(Q-P*r)<=P*n**(j-1)
    # sigma(m)/sigma(L) >= W
    W=F(P*r,Q)*prod(F(p*p+p+1,p*p+p) for p in U)*prod(F(q,q+1) for q in V)
    assert (W-1)*n>c
    print(n,h,U[-1],V[-1], 'floor scaled gain bound', (W-1)*n//1)
    return P,Q,r

if __name__=='__main__':
    assert __debug__
    for row in rows:
        constants(row)
        for n in [T*T,T*T+1,2*T*T-1]:
            S={2,3,2147483647}
            lo,hi=primes(isqrt(n)+1,1),primes(n,-1)
            while len(S)<row[0]:
                S.add(next(lo if len(S)%2 else hi))
            witness(n,S,row)

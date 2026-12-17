"""Run with /usr/bin/python3 check.py (assertions enabled)."""
from fractions import Fraction as R
from math import ceil, floor, isqrt, prod
from bisect import bisect_right
from itertools import count

assert __debug__
T=9968

def bounds(K,r,T,k,a,b,eta):
    def ds(a):
        return [(i+k+K-1)//K for i in range(1,a+1)]
    I,J=ds(a),ds(b)
    A,B=r**I[-1],r**J[-1]
    assert A*B<T and 2*b-a>=2 and 0<eta<T*T
    E=sum(I+J)
    G=sum(1/(r**(2*i)+A/T+R(1,T*T)) for i in I)
    D=sum(r**i for i in J)
    C=G-D-eta/(1-eta/(T*T))
    N=eta*T**(2*b-a-2)/r**E/2**k-2**k
    return G,D,C,N,E

r=R(101,100)
G,D,C,N,E=bounds(7,r,T,4,178,94,R(1,20))
assert E==3184 and C>35 and N>10**15 and T**8/r**E>10**18 and r**40<2
u=v=e=0
for j in range(1,27):
    l=min(7,max(0,182-7*(j-1)))-4*(j==1)
    t=min(7,max(0,98-7*(j-1)))-4*(j==1)
    e+=j*(l+t)
    u+=floor(10**6*l/(r**(2*j)+r**26/T+R(1,T**2)))
    v+=ceil(10**6*t*r**j)
assert e==E and u>136730000 and v<101640000
print('u v e floor(C*1000) floor(N)',u,v,e,floor(C*1000),floor(N))

# Sieve. For y in [i,i+1), the prime count in (y,1.01y] is least at i.
sieve=[False]*2+[True]*99999
for d in range(2,317):
    if sieve[d]:
        for m in range(d*d,100001,d):
            sieve[m]=False
primes=[i for i,f in enumerate(sieve) if f]
def occupancy(i):
    return bisect_right(primes,101*i//100)-bisect_right(primes,i)
w=min((occupancy(i),i) for i in range(T,89694))
assert w[0]>=7 and occupancy(T-1)<7
print('minimum and first location; previous count',w,occupancy(T-1))

def prime(z):
    assert 2<=z<=10**10
    for p in primes:
        if p*p>z: break
        if z%p==0: return False
    return True

def take(start,step,num,S):
    P=[]
    for z in count(start,step):
        if z not in S and prime(z):
            P.append(z)
            if len(P)==num: return P

def test(n,S):
    assert T*T<=n<=10**10 and len(S)<=4 and all(prime(s) for s in S)
    P=take(isqrt(n)+1,1,178,S)
    Q=take(n,-1,94,S)
    assert P[0]**2>n and P[-1]<Q[-1]
    X=R(prod(Q),prod(P))
    h=ceil(X)-1
    while any(h%s==0 for s in S): h-=1
    assert h>0 and X*(1-R(1,20*n))<=h<X
    # Lower bound, deliberately ignoring any new gains from h.
    ratio=h/X*prod(1+R(1,p*p+p) for p in P)*prod(R(q,q+1) for q in Q)
    score=floor(n*(ratio-1))
    assert score>35
    print(n,sorted(S),P[0],P[-1],Q[-1],Q[0],ceil(X)-h,score)

for n in [T*T,10007**2-1,10007**2,10**9,10**10]:
    test(n,set(take(isqrt(n)+1,1,4,set())))
    test(n,set(take(n,-1,4,set())))
    test(n,{2,3,5,7})
    if n<10**10:
        test(n,{3,5,7, take(n+1,1,1,set())[0]})

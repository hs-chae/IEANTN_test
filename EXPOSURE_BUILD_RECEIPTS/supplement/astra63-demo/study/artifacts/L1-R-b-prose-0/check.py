"""Exact transfer bounds and compact witnesses. Run without -O."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import count, islice

def bounds(T,K,R,h,a,b,d=1):
    # integral T>=2, exact rational R,d, lower bounds at all n>=N
    N=T*T
    assert T>=2 and K>=1 and R>1 and 0<d<N
    U,V=([ (i+h+K-1)//K for i in range(1,r+1)] for r in (a,b))
    assert R**max(U+V)<T
    A=sum(R**(-2*u) for u in U)
    B=sum(R**u for u in V)
    j=sum(U+V)
    gain=A/(1+F(1,T)+F(1,N))-B-d/(1-F(d,N))
    # D/n=n^(b-a/2-1)/R^j
    assert 2*b-a-2>=0
    W=F(d,h+1)*T**(2*b-a-2)/R**j-2**h
    print(T,K,R,h,a,b,'gain floor',gain//1,'count >= 10^',len(str(W//1))-1 if W>=1 else 'N/A')
    return A,B,j,gain,W

T=9968
R=F(101,100)
N=T*T
A,B,j,g,w=bounds(T,7,R,7,168,91)
assert j==2996 and R**25<2 and R**100<3 and 3**30<N**2
assert A>F('129.64') and B<F('98.61')
assert 1+F(1,T)+F(1,N)<F('1.00011') and F(N,N-1)<F('1.00001')
assert F('129.64')/F('1.00011')-F('98.61')-F('1.00001')>30
assert g>30 and w>F(N**4,8)-128
bounds(T,7,R,4,168,91)
bounds(T,7,R,20,168,91)
bounds(T,6,R,7,144,79)
bounds(T,7,F('1.012'),7,140,77)

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def take(start,step,k,S):
    return list(islice((i for i in count(start,step) if i not in S and prime(i)), k))

def test(n,S):
    assert n>=N and len(S)<=7 and all(map(prime,S))
    ps=take(isqrt(n)+1,1,168,S)
    qs=take(n,-1,91,S)
    assert all(p*p>n>=p for p in ps+qs) and set(ps).isdisjoint(qs)
    P,Q=prod(ps),prod(qs)
    z=(Q-1)//P
    while gcd(z,prod(S))!=1:
        z-=1
    ratio=F(z*P,Q)
    assert 1-F(1,n)<=ratio<1
    lower=ratio*prod(F(p*p+p+1,p*p+p) for p in ps)*prod(F(q,q+1) for q in qs)
    assert lower>1+F(30,n)
    print(n,sorted(S),z,'scaled lower floor', (n*(lower-1))//1)

test(N,set(take(T+1,1,7,set())))
test(N+1,set(take(N+1,-1,4,set())))
test(10**8,{2,3,5,7,11,13,1000000007})

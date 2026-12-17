"""Exact parameter tests and compressed witness construction. Run without -O."""
from fractions import Fraction as Q
from math import isqrt, prod
from itertools import islice

T = 11562
b = Q(101,100)
N = T*T

def bound(K,u,v,r,d,n=N):
    # perfect square test points only
    x = isqrt(n)
    k = u*K-r
    assert x*x == n and x>=T and b**(u+v)<=x
    assert k>0 and 0<d<=v*K-r
    c = (1-Q(1,x))*(K*sum(b**(-2*i) for i in range(1,u+1))-r)-d*b**v-Q(1,2)
    count = Q(n**d, x**k*4*n*2**r)/b**(v*d+u*k)-2**r
    print('K u v r d n:', K,u,v,r,d,n,'floor c, floor(count/n^2):',c//1,count//(n*n))
    assert c>0 and count>n*n
    return c

assert b**16<Q(118,100) and b**9<Q(11,10)
assert b**2883<3**29<10**14<N*N
assert Q(9999,10000)*(9*(16-Q(136,50))-6)-75*Q(11,10)-Q(1,2)>30
assert bound(9,16,9,6,75)>30
bound(8,16,10,6,67)
bound(9,16,10,12,72)

def primes(lo,hi,reverse=False):
    # all primes in (lo,hi], hi<= 2^31 here
    assert 1<=lo<hi
    for p in (range(hi,lo,-1) if reverse else range(lo+1,hi+1)):
        if all(p%i for i in range(2,isqrt(p)+1)):
            yield p

def example(n):
    # Exact floors of x*b^i and n/B
    X = [isqrt(int(n*b**(2*i))) for i in range(17)]
    pool = []
    for l,h in zip(X,X[1:]):
        nine = list(islice(primes(l,h),9))
        assert len(nine)==9
        pool += nine
    top = list(islice(primes(int(n/b**9),n,True),81))
    assert len(top)==81
    for S in (pool[:6],top[:6],[2,3,5,7,pool[1],top[0]],[3,5,7,11,13,2147483647]):
        assert all(next(primes(s-1,s))==s for s in S)
        ps = [p for p in pool if p not in S][:138]
        qs = [q for q in top if q not in S][:75]
        assert len(set(ps+qs))==213 and min(ps)**2>n and max(ps)<min(qs)<=max(qs)<=n
        P,D = prod(ps),prod(qs)
        a = (D-1)//P
        while any(a%s==0 for s in S):
            a -= 1
        assert all((P*D*a)%s for s in S)
        assert (4*n-1)*D<=4*n*P*a<4*n*D
        # m = L * P*a / D. Discard any further gain in F from a.
        lower = Q(P*a,D)*prod(Q(p*p+p+1,p*p+p) for p in ps)*prod(Q(q,q+1) for q in qs)
        assert n*(lower-1)>30
        print(n,S,'a =',a,'floor scaled lower gain =', (n*(lower-1))//1)

for n in (N,N+1,15001**2-1):
    example(n)

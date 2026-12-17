"""Exact arithmetic checks; run with assertions enabled."""
from fractions import Fraction as F
from math import prod, isqrt, gcd
if not __debug__:
    raise RuntimeError('assertions required')
T = 9968
N = T*T
h = F('1.01')

# B > n^k / C; e=1/4
def check(i,j,r,d,s,a,b,H,C,c):
    a,b,H=map(F,(a,b,H))
    assert r+s<=7*i and d+s<=7*j
    assert h**i<a<b*T and h**j*b<1
    assert a*a+a/T+F(1,N)<H
    assert r/H-d/b-F(1,2)>c
    assert C*b**d>a**r
    assert r%2==0
    k=d-r//2
    assert k>=2
    # multiplicity divided by n has increasing lower bound
    count=F(N**(k-2),4*C*(s+1))-F(2**s,N)
    assert count>1
    print('s,c, guaranteed multiples of n:',s,c,int(count))
check(10,6,66,36,4,'1.105','0.94','1.222',10000,15)
check(14,10,74,41,24,'1.15','0.90','1.323',4000000,9)

def prime(p):
    return p>=2 and all(p%j for j in range(2,isqrt(p)+1))

def take(start,step,k,S):
    ans=[]
    while len(ans)<k:
        if start not in S and prime(start):
            ans.append(start)
        start+=step
    return ans

def witness(n,S,r,d,c):
    assert all(prime(p) for p in S)
    qs=take(isqrt(n)+1,1,r,S)
    ps=take(n,-1,d,S)
    assert max(qs)<min(ps)
    Q,D=prod(qs),prod(ps)
    t=(D-1)//Q
    while gcd(t,prod(S))!=1:
        t-=1
    assert 0<t*Q<D and (4*n-1)*D<=4*n*t*Q
    gain=F(t*Q,D)*prod(F(q*q+q+1,q*q+q) for q in qs)*prod(F(p,p+1) for p in ps)
    assert gain>1+F(c,n)
    print('n, |S|, last q, last p, t, floor of certified c:',n,len(S),qs[-1],ps[-1],t,int(n*(gain-1)))

witness(N,{2,3,5,7},66,36,15)
witness(N+1,set(take(T+1,1,2,[])+take(N+1,-1,2,[])),66,36,15)
witness(N+12345,{3,5,7,1000000007},66,36,15)
witness(N,set(take(2,1,24,[])),74,41,9)

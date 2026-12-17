"""Run without -O. Exact integer and rational checks; no external packages."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from itertools import islice

T = 11562
N = T*T
r = F(101,100)
a,b = F(115,100),F(1084,1000)
assert r**14<a and r**8<b and a**120*b**65 < 4*10**9
assert F(9072,100)<120/(a*(a+F(1,T)))<91
assert 65*b == F(7046,100)
assert N>10**8 and N*N>2*140*10**9

def verify(T,K,r,i,j,h,A,B,a,b,d,c,power):
    # sufficient conditions for > n**power witnesses for all n>=T**2
    assert A%2==0 and i*K>=A+h and j*K>=B+h
    assert a>=r**i and b>=r**j and a*b<T
    G,D=A/(a*(a+F(1,T))), B*b
    n=T*T
    assert 0<d<n and D<n
    margin=G-D-d-G*(D+d)/n
    assert margin>c>0
    k=B-A//2-1
    assert k>=power>=0
    assert d*n**k/((h+1)*a**A*b**B)>n**power+2**h
    print('h',h,'lower c (rounded down to .001)', margin*1000//1,'/1000')

verify(T,9,r,14,8,6,120,65,a,b,F(1,5),20,2)
verify(T,9,r,18,13,40,122,71,r**18,r**13,F(1,5),4,5)

# Finite occupancy test below 89693; count (k,1.01 k] with k=floor y.
M=100000
sieve=[True]*(M+1)
sieve[:2]=[False,False]
for i in range(2,isqrt(M)+1):
    if sieve[i]:
        for j in range(i*i,M+1,i):
            sieve[j]=False
pi=[0]
for x in range(1,M+1):
    pi.append(pi[-1]+sieve[x])
low,k=min((pi[101*k//100]-pi[k],k) for k in range(T,89693))
assert low>=9
print('finite occupancy minimum',low,'first at',k)
assert (1+F(1,10**3))**9<r

def prime(v):
    return v>=2 and all(v%i for i in range(2,isqrt(v)+1))

def pool(start,step,S,count):
    return list(islice((x for x in range(start,1 if step<0 else 2*start,step)
                         if x not in S and prime(x)),count))

def demo(n,S):
    assert len(S)<=6 and all(prime(s) for s in S)
    qs=pool(isqrt(n)+1,1,S,120)
    ps=pool(n,-1,S,65)
    assert len(qs)==120 and len(ps)==65
    assert qs[-1]**2<=a*a*n and ps[-1]*b>n
    Q,P=prod(qs),prod(ps)
    u=(P-1)//Q
    while gcd(u,prod(S))!=1:
        u-=1
    scale=F(Q*u,P)
    assert 1-F(1,5*n)<=scale<1
    ratio=scale*prod(1+F(1,q*(q+1)) for q in qs)*prod(F(p,p+1) for p in ps)
    assert ratio>1+F(20,n)
    print('n',n,'S',sorted(S),'u',u,'floor certified gain times n',(ratio-1)*n//1)

demo(N,{2,3,5,7,11,13})
demo(N,set(pool(T+1,1,set(),6)))
demo(N+1,set(pool(N+1,-1,set(),6)))
demo(10**9,{3,5,7,11,13,1000000007})

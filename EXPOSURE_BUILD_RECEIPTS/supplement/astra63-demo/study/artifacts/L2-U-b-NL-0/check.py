"""Run with python3 (assertions on); no external dependencies."""
from fractions import Fraction as Q
from math import prod, isqrt
from bisect import bisect_right
from itertools import combinations
if not __debug__:
    raise RuntimeError("Enable assertions")

def sieve(U):
    f = bytearray([1]) * (U+1)
    f[:2] = bytes(2)
    for i in range(2, isqrt(U)+1):
        if f[i]:
            f[i*i::i] = bytes((U-i*i)//i+1)
    return [i for i in range(2, U+1) if f[i]]

def occupancy(T,b,K):
    # finite part including the switch; on [j,j+1) worst at j
    assert b*89693 <= 100000
    ps = sieve(100000)
    worst = min((bisect_right(ps,b*j)-bisect_right(ps,j),j)
                for j in range(T,89694))
    assert worst[0]>=K
    # log(89693)>11, since exp(1)<11/4
    assert Q(11,4)**11<89693
    assert (1+Q(1,11**3))**K<=b
    print("minimum (count, left)", worst)

def model(T,b,K,h,u,v,A,B,k,r,d,c,w):
    # Sufficient uniform conditions for c and > n/w witnesses
    n=T*T
    assert T>1 and b>1 and b**u<=A and b**v<=B and A*B<=T
    assert min(u,v,k,r,K)>0 and h>=0
    assert k+h<=u*K and r+h<=v*K and 0<d<n
    assert 2*r-k>=4
    assert d/((h+1)*B**r*A**k)-Q(2**h,n)>Q(1,w)
    g=k/(A*A+A/T)
    loss=d+r*B
    assert loss<n and g-loss-loss*g/n>c>0
    print("uniform",T,b,K,h,k,r,c,w)

def prime(a):
    return a>=2 and all(a%i for i in range(2,isqrt(a)+1))

def test(n):
    # Adversarial protections and exact factored witnesses
    small=[i for i in range(isqrt(n)+1,isqrt(n)+2000) if prime(i)]
    big=[i for i in range(n,n-2000,-1) if prime(i)]
    S=[2,3,5,7,small[0],small[1],big[0],n+1]
    while not prime(S[-1]):
        S[-1]+=1
    assert len(set(S))==8 and all(map(prime,S))
    P=[p for p in small if p not in S][:28]
    R=[q for q in big if q not in S][:16]
    assert len(P)==28 and len(R)==16
    assert max(P)<min(R) and max(P)**2<=Q(21,20)**2*n
    assert min(R)*21>20*n
    X=Q(prod(R),prod(P))
    lo=X*(1-Q(1,10*n))
    ceil=lambda a:-(-a.numerator//a.denominator)
    count=0
    for i in range(len(S)+1):
        for J in combinations(S,i):
            e=prod(J)
            count+=(-1)**i*(ceil(X/e)-ceil(lo/e))
    assert count*1000>n
    t=ceil(X)-1
    while not all(t%s for s in S):
        t-=1
    assert lo<=t<X
    bound=t/X*prod(1+Q(1,p*p+p) for p in P)*prod(Q(q,q+1) for q in R)
    assert n*(bound-1)>8
    print("n,count,t,floor certified gain times n:",n,count,t,int(n*(bound-1)))

b=Q(101,100)
A=Q(21,20)
T=11562
occupancy(T,b,9)
model(T,b,9,8,4,4,A,A,28,16,Q(1,10),8,1000)
# weaker count, wider intervals
model(12000,Q(51,50),6,6,4,4,Q(11,10),Q(11,10),18,11,Q(1,10),2,2000)
for n in [T*T,T*T+1,(T+1)**2-1,10**10]:
    test(n)

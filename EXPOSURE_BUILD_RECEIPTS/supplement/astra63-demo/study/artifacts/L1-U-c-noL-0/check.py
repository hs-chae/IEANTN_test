"""Run with /usr/bin/python3 check.py (assertions enabled)."""
from fractions import Fraction as F
from math import prod, isqrt
from bisect import bisect_right
from itertools import count

if not __debug__:
    raise RuntimeError("assertions required")

def transfer(T,d,K,r,i,j,a,b,h,c,f):
    # f is requested multiplicity coefficient for n^(b-a/2-1).
    U,V = d**i,d**j
    assert d > 1 and T > U*V and min(i,j,K)>0 and r>=0
    assert 0<=a<=i*K-r and 0<=b<=j*K-r and 2*b>=a+2
    A,B = a/(U**2+U/T),b*V
    assert h>0 and B+h<T**2
    C=A-B-h-A*(B+h)/T**2
    g=h/((r+1)*U**a*V**b)-F(2**r,T**(2*b-a-2))
    assert C>c and g>f
    print("floors: 1e6 C,",C*10**6//1,"; 1e12 count coefficient,",g*10**12//1)
    return U,V,A,B

T,d=9968,F(101,100)
U,V,A,B=transfer(T,d,7,24,12,9,60,33,F(3,4),10,F(1,10**6))
assert U<F(1127,1000) and V<F(1094,1000) and d**1017<25000
assert 47<A<60 and B<F(3611,100) and F(2**24,T**4)<F(2,10**7)
# weaker input example
transfer(T,d,6,12,12,9,60,33,F(3,4),10,F(1,10**6))

# Independent check of finite occupancy segment.
N=100000
sieve=bytearray([1])*(N+1)
for i in range(2,isqrt(N)+1):
    if sieve[i]:
        for j in range(i*i,N+1,i):
            sieve[j]=0
pr=[i for i in range(2,N+1) if sieve[i]]
def slack(y):
    return 101*y-100*pr[bisect_right(pr,y)+6]
assert slack(T-1)<0
print("slack at T-1:",slack(T-1))
w=min((slack(y),y) for y in range(T,89694))
assert w[0]>=0
print("min slack, location:",w)

def prime(t):
    assert 2<=t<=N*N
    for p in pr:
        if p*p>t: break
        if t%p==0: return False
    return True

def sample(n):
    # First 84 p, last 63 q, with exact endpoint tests.
    ps=pr[bisect_right(pr,isqrt(n)):][:84]
    qs=[]
    for t in count(n,-1):
        if prime(t): qs.append(t)
        if len(qs)==63: break
    assert len(ps)==84 and ps[-1]**2<=U**2*n and qs[-1]*V>n
    assert ps[-1]<qs[-1] and qs[-1]**2>n
    for S in [ps[:24],qs[:24],pr[:24],ps[:10]+qs[:10]+pr[:4],
              pr[1:5]]:
        pset=[p for p in ps if p not in S][:60]
        qset=[q for q in qs if q not in S][:33]
        P,Q=prod(pset),prod(qset)
        z=(Q-1)//P
        while any(z%s==0 for s in S): z-=1
        size=F(z*P,Q)
        assert 1-F(3,4*n)<=size<1
        gain=size*prod(1+F(1,p*(p+1)) for p in pset)*prod(F(q,q+1) for q in qset)
        assert n*(gain-1)>10
        yield n*(gain-1)

for n in (T*T,T*T+1,100000000,123456789,999999937):
    print(n,"worst floor of certified n-scaled gain:",min(sample(n))//1)

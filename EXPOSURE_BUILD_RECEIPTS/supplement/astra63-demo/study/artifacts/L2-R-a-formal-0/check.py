"""Run with python3 (assertions enabled); exact integers and rationals."""
from fractions import Fraction as Q
from math import isqrt, prod, gcd
T, r = 11562, Q(101,100)
K,i,j,h,a,b = 9,24,13,6,210,111
N=T*T
assert a==i*K-h and b==j*K-h and r**(i+j)<2<=T
e=K*(i*(i+1)+j*(j+1))//2
assert e==3519 and 2*b-a==12
G=K*sum(1/(r**(2*k)+2*r**k/T) for k in range(1,i+1))-h
H=K*sum(r**k for k in range(1,j+1))-h
assert G>=9*((1-r**-48)/(r*r-1)-Q(96,T))-6>Q(1639,10)
assert H==9*r*(r**13-1)/(r-1)-6<Q(1196,10)
assert G-H-Q(N,N-1)>43
count=N**5/(64*r**e)-64
assert count>10**23
print("guaranteed count floor at N:",int(count))
def prime(p):
    return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
def test(n,kind):
    # sample first K primes in each block using squared endpoints
    def sample(lo,hi):
        out=[]
        for p in range(isqrt(int(lo))+1,isqrt(int(hi))+1):
            if prime(p):
                out.append(p)
                if len(out)==K: return out
        raise ValueError("insufficient primes")
    U=sum((sample(n*r**(2*k-2),n*r**(2*k)) for k in range(1,i+1)),[])
    V=sum((sample(n*n/r**(2*k),n*n/r**(2*k-2)) for k in range(1,j+1)),[])
    S=[U[:6],V[:6],[2,3,5,7,11,13],[3,5,7,U[0],V[0],1000000007]][kind]
    assert len(set(S))==6 and all(map(prime,S))
    A=[p for p in U if p not in S][:a]
    B=[p for p in V if p not in S][:b]
    assert len(A)==a and len(B)==b and len(set(A+B))==a+b
    assert all(n<p*p and p<=n for p in A+B)
    R=Q(prod(B),prod(A))
    assert R>=n**6/r**e
    t=int(R)
    while t>=R or gcd(t,prod(S))!=1: t-=1
    assert (1-Q(1,n))*R<=t<R
    ratio=t/R*prod(1+Q(1,p*p+p) for p in A)*prod(Q(p,p+1) for p in B)
    assert n*(ratio-1)>43
    print(n,kind,"floor scaled lower gain:",int(n*(ratio-1)))
if not __debug__: raise RuntimeError("enable assertions")
for n in [N,N+1,2*N+17]:
    for k in range(4): test(n,k)

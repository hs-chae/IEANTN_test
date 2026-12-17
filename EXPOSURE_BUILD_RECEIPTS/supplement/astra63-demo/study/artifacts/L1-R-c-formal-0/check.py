"""Exact arithmetic checks for the protected exchange; run without -O."""
from fractions import Fraction as F
from math import prod, isqrt

def bounds(T,B,K,a,b,h,d,r,eta,D):
    # certificate at x=T; count bound scales by (x/T)**(2*d-h-2)
    # before subtracting 2**r; gain lower bound increases with x.
    assert B>1 and T>=B**(a+b) and min(K,a,b,h,d)>0 and r>=0
    assert h+r<=a*K and d+r<=b*K and 2*d-h>=2
    assert 0<eta<=F(T*T,2) and D>0
    def labels(l,m):
        return [B**i for i in range(1,l+1) for _ in range(K)][-m:]
    U,V=labels(a,h),labels(b,d)
    gain=sum(1/(u*(u+F(1,T))) for u in U)
    C=gain-F(h,2*T*T)-sum(V)-2*eta
    count=D*eta*T**(2*d-h-2)/(prod(U)*prod(V))-2**r
    return C,count

T=9968
B=F(101,100)
assert B**31<2
assert F(9998,10000)*7*sum(B**(-i*2) for i in range(1,21))-4>F('110.32')
assert 7*sum(B**i for i in range(1,12))-5<F('76.78')
assert T**6/B**1923>4804000000000000
assert prod(1-F(1,p) for p in [3,5,7,11])>F(1,3)
for den,wanted in [(3,400000000000000),(5,240000000000000)]:
    C,N=bounds(T,B,7,20,11,136,72,4,F(1,4),F(1,den))
    assert C>33 and N>wanted
    print('D=1/%d: C (rounded), count bound (floor)'%den,round(float(C),5),int(N))
# Changed occupancy and protection; D=1/9 for any eight primes.
C,N=bounds(10000,B,6,20,12,112,62,8,F(1,4),F(1,9))
print('alternate: floors',int(C),int(N))
assert C>20 and N>1000000

def primes(L,H):
    for v in range(int(L)+1,int(H)+1):
        if v>=2 and all(v%i for i in range(2,isqrt(v)+1)):
            yield v

def bands(z,step,k):
    A=[]
    for _ in range(k):
        y=z*step
        gen=primes(min(y,z),max(y,z))
        A.extend(next(gen) for _ in range(7))
        z=y
    return A

# Represent L implicitly; the witness is t*L/R.
x=T
n=x*x
pp=bands(x,B,20)
qq=bands(n,1/B,11)
for S in [{3,5,7,11},{pp[0],pp[1],qq[-1],qq[-2]},{2,3,5,7}]:
    P=[p for p in pp if p not in S][-136:]
    Q=[q for q in qq if q not in S][-72:]
    assert len(set(P))==136 and len(set(Q))==72
    assert x<min(P)<=max(P)<min(Q)<=max(Q)<=n
    R=F(prod(Q),prod(P))
    t=(R.numerator-1)//R.denominator
    while any(t%s==0 for s in S):
        t-=1
    assert 1-F(1,4*n)<t/R<1
    lower=(t/R)*prod(1+F(1,p*(p+1)) for p in P)/prod(1+F(1,q) for q in Q)
    assert lower>1+F(33,n)
    print('S, t, certified c (floor)',sorted(S),t,int(n*(lower-1)))

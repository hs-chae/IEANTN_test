"""No options. Run with python3 without -O. All certificate tests are exact."""
from fractions import Fraction as F
from bisect import bisect_right
from math import isqrt, prod, factorial

def sieve(top):
    a = bytearray([1])*(top+1)
    a[0:2] = bytes(2)
    for d in range(2,isqrt(top)+1):
        if a[d]:
            a[d*d::d] = bytes((top-d*d)//d+1)
    return [i for i in range(top+1) if a[i]]

T, w = 9968, F(101,100)
N = T*T
pr = sieve(100000)
def occupancy():
    # Only left endpoints at which the lower cutoff can shed a prime.
    def count(y):
        return bisect_right(pr,y*w)-bisect_right(pr,y)
    ends = [T]+[p for p in pr if T<p<=89693]
    assert w*89693 <= pr[-1]
    lo = min((count(y),y) for y in ends)
    print("finite occupancy (min, first attaining endpoint)",lo)
    assert lo[0]>=7
    # e < 11/4 by bounding the tail starting with 1/4!
    assert sum(F(1,factorial(j)) for j in range(4))+F(5,4*24)<F(11,4)
    assert F(11,4)**11<89693
    assert (1+F(1,11**3))**7<w

def certificate(K,h,i,j,r,b):
    A,B=w**i,w**j
    assert r+h<=i*K and b+h<=j*K
    assert A*B<T and b*B<N and 2*b-r==4
    g=r/(A*A+A/T)
    loss=b*B+F(1,2)
    # dropping positive cross term from combined loss factors
    c=g-loss-g*loss/N
    rho=1/(2*B**b*A**r*(h+1))-F(2**h,N)
    print("K,h",K,h,"guaranteed c >=",int(c*1000),"/1000",
          "count/n >=",rho*10**6//1,"/1000000")
    return c,rho

def sample(n,shift):
    # Exact candidates in the narrow windows. Trial divisors from pr.
    assert isqrt(n)<=pr[-1]
    def prime(z):
        assert z>=2
        for d in pr:
            if d*d>z: break
            if z%d==0: return False
        return True
    P0 = [p for p in pr if p*p>n and p*p<=w**14*n]
    Q0 = []
    for q in range(n, isqrt(n), -1):
        if prime(q):
            Q0.append(q)
            if len(Q0)==31: break
    assert len(Q0)==31 and Q0[-1]*w**5>n
    S = set((P0[:10]+Q0[:10]+pr[:10]+[1000000007]*10)[shift:shift+10])
    assert all(prime(s) for s in S)
    P = [p for p in P0 if p not in S][:38]
    Q = [q for q in Q0 if q not in S][:21]
    assert len(P)==38 and len(Q)==21 and min(Q)>max(P)
    X=F(prod(Q),prod(P))
    k=(X.numerator-1)//X.denominator
    while any(k%s==0 for s in S): k-=1
    assert (1-F(1,2*n))*X <= k < X
    gain=n*(k/X * prod(1+F(1,p*(p+1)) for p in P)
            *prod(F(q,q+1) for q in Q)-1)
    assert gain>10
    print("n,shift,k,floor(gain lower bound)",n,shift,k,gain//1)

if __name__=="__main__":
    occupancy()
    assert w**14<F(115,100) and w**5<F(1052,1000) and w**371<50
    assert 38/(F(115,100)+F(2,T))>33
    assert F(33)-F(226,10)*(1+F(33,N))>10
    assert F(N,1100)-1024>F(N,1200)
    c,rho=certificate(7,10,7,5,38,21)
    assert c>10 and rho>F(1,1200)
    c,rho=certificate(4,4,8,5,28,16)
    assert c>6 and rho>F(1,1000)
    for n in [N,N+1,10**8,10**9+7]:
        for shift in [0,10,20,25]:
            sample(n,shift)

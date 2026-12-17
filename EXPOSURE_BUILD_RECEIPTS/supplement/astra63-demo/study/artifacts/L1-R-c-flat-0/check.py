"""Exact rational transfer data, finite occupancy check, and witness tests."""
from fractions import Fraction as F
from math import isqrt, prod, gcd
from bisect import bisect_right

def data(T,K,r,s,a,b,d):
    # Lower endpoint n=T^2; M positive here propagates when b-a/2>=1.
    assert isinstance(r,F) and isinstance(d,F)
    def h(i):
        return (i+s+K-1)//K
    def H(j):
        return sum(map(h,range(1,j+1)))
    A=sum(r**(-2*h(i)) for i in range(1,a+1))
    B=sum(r**h(i) for i in range(1,b+1))
    J=H(a)+H(b)
    assert T>r**(h(a)+h(b)) and 0<d<T*T
    C=A/(1+F(1,T)+F(1,T*T))-B-d/(1-d/(T*T))
    M=d*F(T)**(2*b-a-2)/2**s/r**J-2**s
    return A,B,J,C,M

T=9968
n=T*T
r=F(101,100)
a,b=150,82
A,B,J,C,M=data(T,7,r,4,a,b,F(1,2))
assert A>F('119.55') and B<88 and J==2335
assert 1+F(1,T)+F(1,n)<F('1.0002') and F(n,2*n-1)<F('0.501')
assert F('119.55')/F('1.0002')-88-F('0.501')>31
assert r**35<2 and r**2400<3**24<n*n
assert M>F(n**4,32)-16>F(n**4,40)
print('floor(1000 C), floor(M):',int(1000*C),int(M))

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

P0=[p for p in range(T,101001) if prime(p)]
def occupancy(y):
    return bisect_right(P0,101*y//100)-bisect_right(P0,y)
w,y=min((occupancy(y),y) for y in [T]+P0 if y<=100000)
print('minimum occupancy, first endpoint:',w,y)
assert w>=7

def take(start,step,length,avoid):
    p=start
    out=[]
    while len(out)<length:
        if p not in avoid and prime(p):
            out.append(p)
        p+=step
    return out

def test(S):
    assert len(set(S))<=4 and all(map(prime,S))
    ps=take(T+1,1,a,S)
    qs=take(n,-1,b,S)
    assert T<ps[0]<=ps[-1]<qs[-1]<=qs[0]<=n
    D=F(prod(qs),prod(ps))
    t=(D.numerator-1)//D.denominator
    while gcd(t,prod(S))!=1:
        t-=1
    assert (1-F(1,2*n))*D<=t<D
    # rational lower bound from m/L and F(U)/F(L)
    G=t/D*prod(F(p*p+p+1,p*p+p) for p in ps)*prod(F(q,q+1) for q in qs)
    assert n*(G-1)>C
    print('S, t, floor(n*(G-1)):',S,t,int(n*(G-1)))

test(P0[:4])
test(take(n,-1,4,[]))
test([2,3,5,7])
test([3,5,7,take(n+1,1,1,[])[0]])

for K,s,c in [(6,4,26),(7,12,27),(5,10,15)]:
    _,_,_,low,count=data(T,K,r,s,a,b,F(1,2))
    assert low>c and count>10**25
print('variant checks passed')

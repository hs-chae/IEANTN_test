"""Python 3, run without -O. Integer and rational checks only."""
from fractions import Fraction as F
from math import prod, isqrt
w = F(101,100)
assert w**55 < 2 and 10000**2 * 1000 > 999*(10000**2+10001)
N=10**8
for h,g,B,r in [(1,F(44,10),71,5),(9,F(52,100),1400,3)]:
    G = F(999,1000)*sum(w**(-2*(j+h)) for j in range(1,25))
    G -= sum(w**(j+h) for j in range(1,14))
    assert G>g and w**(391+37*h)<B
    assert N**8 > 2*max(N**r,2**(9*h))*(9*h+1)*B**9
    print(h, 'G lower bound in millionths', G*10**6//1)

def prime(p):
    return p>=2 and all(p%i for i in range(2,isqrt(p)+1))

def take(start,step,k,S):
    a=[]
    while len(a)<k:
        if start not in S and prime(start):
            a.append(start)
        start+=step
    return a

def test(n,h):
    x=isqrt(n)
    S=set(([3,5,7,11] if h==1 else [2]+take(3,1,60,set())))
    k=1 if h==1 else 10
    S.update(take(x+1,1,k,set())+take(n,-1,k,set()))
    assert len(S)<=9*h and all(map(prime,S))
    q=take(x+1,1,216,S)
    p=take(n,-1,117,S)
    assert x<min(q)<=max(q)<min(p)<=max(p)<=n
    X=F(prod(p),prod(q))
    t=(X.__ceil__()-1)
    while any(t%s==0 for s in S):
        t-=1
    assert 1-F(1,n)<=t/X<1
    # Exact lower bound on sigma ratio via F(At)>=F(A).
    bound=t/X*prod(1+F(1,i*i+i) for i in q)/prod(1+F(1,i) for i in p)
    c=n*(bound-1)
    assert c>(37 if h==1 else 2)
    print(n,len(S),min(q),max(q),min(p),max(p), 'coefficient floor',c//1)

for n in (11562**2,11563**2-1):
    for h in (1,9):
        test(n,h)

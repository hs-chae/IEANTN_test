"""Exact reproducibility checks. Run without -O."""
from fractions import Fraction as F
from math import prod, isqrt
from itertools import combinations
import sys
if not __debug__:
    sys.exit("assertions required")
T = 11562
U = T*T

def prime(n):
    return n >= 2 and all(n % i for i in range(2,isqrt(n)+1))

# Check the granted input below the published cutoff. Only prime
# left endpoints can lower occupancy after the initial point.
ps = [i for i in range(2,100001) if prime(i)]
from bisect import bisect_right
def occ(t):
    return bisect_right(ps,101*t//100)-bisect_right(ps,t)
print("minimum and first attaining start",min((occ(t),t) for t in range(T,89694)))
assert min(map(occ,range(T,89694))) >= 9

def uniform(R,K,T,i,j,h,a,b,w,c,d):
    # Sufficient test: D>c and M>n/d at T^2 and beyond
    A,B = R**i,R**j
    n = T*T
    assert A*B<T and T>=B and i*K>=a+h and j*K>=b+h
    assert 0<w<n and 2*b-a>=4
    D = a/(A*A+A/T+F(1,n))-b*B-w/(1-w/n)
    M = w/(n*(h+1))*(n/B)**b/(A*T)**a-2**h
    print("h",h,"floor(1000D)",int(1000*D),"floor(M)",M//1)
    assert D>c and M>F(n,d)
uniform(F(101,100),9,T,2,2,6,12,8,F(1,10),3,200)
uniform(F(101,100),9,T,10,10,50,40,24,F(1,10),6,1)

def test(n,S):
    assert len(set(S))==len(S)<=6 and all(map(prime,S))
    def take(start,step,k):
        z=[]
        while len(z)<k:
            if start not in S and prime(start):
                z.append(start)
            start+=step
        return z
    p = take(isqrt(n)+1,1,12)
    q = take(n,-1,8)
    A = F(101,100)**2
    assert max(p)**2<=A*A*n and min(q)*A>n
    P,Q = prod(p),prod(q)
    lo = ((10*n-1)*Q)//(10*n*P)+1
    hi = (Q-1)//P
    count=0
    for k in range(len(S)+1):
        for sub in combinations(S,k):
            z=prod(sub)
            count+=(-1)**k*(hi//z-(lo-1)//z)
    assert count*200>n
    r=next(t for t in range(lo,hi+1) if all(t%s for s in S))
    assert P*r<Q
    # lower bound on sigma ratio for the entire family
    lower = F(P*lo,Q)*prod(F(t*t+t+1,t*t+t) for t in p)*prod(F(t,t+1) for t in q)
    assert n*(lower-1)>3
    print("n S count floor(1000*n*(lower-1))",n,S,count,(1000*n*(lower-1))//1)
    print("P factors",p,"Q factors",q,"sample r",r)
test(U,[2,3,5,7,11,13])
test(U,ps[bisect_right(ps,T):bisect_right(ps,T)+6])
test(U+1,[3,5,7,11,13,1000000007])
test(10**10,[s for s in range(10**10,10**10-500,-1) if prime(s)][:6])

"""Run with python3 (without -O). Only integer and rational arithmetic."""
from fractions import Fraction as F
from math import prod, isqrt

T = 11562
N = T*T
r, R, D = F(101,100), F(105,100), F(104,100)
assert r**4<R and r**3<D and R*D<2
assert R**30*D**19<10
assert R**2+R/T+F(1,N)<F(111,100)
assert F(N,10*N-1)<F(11,100)
assert 30/F(111,100)-19*D-F(11,100)>7
assert F(N**3,700)-64>F(N**3,800)

# Independent check of the finite part of occupancy
assert 3**10<89693 and F(1001,1000)**9<r
limit = 101000
prime = [False,False]+[True]*(limit-1)
for i in range(2,isqrt(limit)+1):
    if prime[i]:
        for j in range(i*i, limit+1, i):
            prime[j]=False
pi=[0]
for i in range(1,limit+1):
    pi.append(pi[-1]+prime[i])
print("minimum (count, floor):",
      min((pi[101*k//100]-pi[k],k) for k in range(T,100001)))
assert all(pi[101*k//100]-pi[k]>=9 for k in range(T,100001))

def isprime(v):
    return v>=2 and all(v%d for d in range(2,isqrt(v)+1))

def select(seq,S,k):
    out=[]
    for p in seq:
        if p not in S and isprime(p):
            out.append(p)
            if len(out)==k:
                return out
    raise ValueError("too few primes")

def test(n,S):
    assert n>=N and len(S)<=6 and all(map(isprime,S))
    P=select(range(isqrt(n)+1, isqrt(105**2*n//100**2)+1),S,30)
    Q=select(range(n,100*n//104,-1),S,19)
    A,B=prod(P),prod(Q)
    t=(B-1)//A
    while t>0 and any(t%s==0 for s in S):
        t-=1
    assert (10*n-1)*B < 10*n*A*t < 10*n*B
    lower=F(A*t,B)*prod(1+F(1,p*p+p) for p in P)*prod(F(q,q+1) for q in Q)
    gain=n*(lower-1)
    assert gain>7
    print("n",n,"S",sorted(S),"t",t,"floor of certified gain coefficient",int(gain))

test(N,{2,3,5,7,11,13})
test(N,set(select(range(T+1,2*T),set(),6)))
test(N,set(select(range(N,N//2,-1),set(),6)))
test(N+1,{2,11579,2147483647} if isprime(11579) else {2,2147483647})
test(10**10,set())

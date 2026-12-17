"""Run without -O. Exact integer/rational tests; no floating point."""
from fractions import Fraction as F
from math import isqrt, prod

T = 9968
u = F(101,100)

def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))

def finite():
    # On [a,a+1) the same primes work as at a.
    ps = [x for x in range(T+1,101001) if prime(x)]
    i = j = 0
    worst = (len(ps),0)
    for a in range(T,100001):
        while i < len(ps) and ps[i] <= a:
            i += 1
        while j < len(ps) and 100*ps[j] <= 101*a:
            j += 1
        worst = min(worst,(j-i,a))
    print("min count, first left endpoint:", worst)
    assert worst[0] >= 7

def check(T,K,u,H,i,j,k,r,d,c):
    N = T*T
    A,B = u**i,u**j
    assert k <= i*K-H and r <= j*K-H and A*B < T
    assert 0 < d < N and k%2 == 0 and r-k//2 >= 2
    C = k/(A*A+A/T+F(1,N))-r*B-d/(1-d/N)
    # lower count divided by n is increasing
    
    count = d*N**(r-k//2-1)/(2**H*A**k*B**r)-2**H
    print("floor(100*C), floor(count/N):", int(100*C), int(count/N))
    assert C > c and count >= N
    if H == 4:
        assert 1577 < 100*C < 1578 and 101*N < count < 102*N

def take(start,step,k,S):
    ps = []
    while len(ps)<k:
        if start not in S and prime(start):
            ps.append(start)
        start += step
    return ps

def test(n,S):
    assert len(S)<=4 and all(map(prime,S))
    P = take(isqrt(n)+1,1,66,S)
    Q = take(n,-1,36,S)
    assert P[-1]**2 <= n*u**20 and Q[-1]*u**6 > n and P[-1]<Q[-1]
    U,V = prod(P),prod(Q)
    # m/L = a U/V; check first ten admissible a from top.
    a = (V-1)//U
    R = prod(F(p*p+p+1,p*p+p) for p in P)*prod(F(q,q+1) for q in Q)
    for _ in range(10):
        while any(a%s==0 for s in S):
            a -= 1
        t = F(a*U,V)
        assert 1-F(1,10*n)<t<1
        assert t*R > 1+F(14,n)
        a -= 1
    print(n,sorted(S),"floor(scaled gain bound, last):",int(n*(t*R-1)))

if __name__ == "__main__":
    assert __debug__
    finite()
    check(T,7,u,4,10,6,66,36,F(1,10),14)
    # weaker occupancy by grouping pairs of bands and discarding two primes
    check(T,12,u*u,6,6,4,66,36,F(1,10),11)
    for n in (T*T,10**8+1,10**9):
        test(n,set(take(isqrt(n)+1,1,4,())))
        test(n,set(take(n,-1,4,())))
        test(n,{2,3,5,2147483647})

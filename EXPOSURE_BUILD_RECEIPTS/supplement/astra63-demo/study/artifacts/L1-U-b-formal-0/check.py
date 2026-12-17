"""Run without -O. All decisions use integers or exact rational numbers."""
from fractions import Fraction as F
from math import prod, isqrt
from bisect import bisect_right

T = 9968
R = F(101, 100)
N = T*T
assert R**45 < 2
assert N > 90000000
assert 90000000**2 > 4*71*12*10**12 and 90000000**4 > 2**70
assert F(168*100,N) < F(1,1000)
assert F(11,10)**13 < 4

def primes(lo,hi):
    # Closed interval, by segmented sieve
    ok = bytearray([1])*(hi-lo+1)
    for k in range(2,isqrt(hi)+1):
        for j in range(max(k*k, ((lo+k-1)//k)*k), hi+1, k):
            ok[j-lo] = 0
    return [lo+i for i,b in enumerate(ok) if b and lo+i >= 2]

ps = primes(2,100000)
def occupancy(y):
    return bisect_right(ps,101*y//100)-bisect_right(ps,y)
print("min occupancy through 89693:", min(occupancy(y) for y in range(T,89694)))
assert all(occupancy(y)>=7 for y in range(T,89694))
print("at 9967:",occupancy(9967))
assert F(1001,1000)**7 < R # join when log y >= 10

small = primes(T+1, 2*T)
assert primes(1000000007,1000000007)
big = primes(N-100000,N)[::-1]
for h,u,v,c,e,al,bu,cap in [
        (7,168,91,30,2996,'129.6','98.61',10**13),
        (70,112,63,4,3017,'77.81','73.17',12*10**12)]:
    a,b = [[(h+i+6)//7 for i in range(1,k+1)] for k in (u,v)]
    A = sum(R**(-2*i) for i in a)/(1+F(1,T))
    B = sum(R**i for i in b)
    assert A>F(al) and B<F(bu)
    assert sum(a+b)==e and R**e<cap and a[-1]+b[-1]<=45
    assert 2*v-u==14
    D = A-B-F(1,2)-A*(B+F(1,2))/N
    assert D>c
    assert N**6/(2*(h+1)*R**e)-2**h>N**4
    print(h,"floor(1000D)",int(1000*D))
    for S in [set(ps[:h]),set(small[:h]),set(big[:h]),set([2,small[0],big[0],1000000007])]:
        p = [i for i in small if i not in S][:u]
        q = [j for j in big if j not in S][:v]
        assert len(p)==u and len(q)==v and max(p)<min(q)
        P,Q = prod(p),prod(q)
        t = (Q-1)//P
        while any(t%s==0 for s in S):
            t -= 1
        r = F(t*P,Q)
        assert 1-F(1,2*N)<=r<1
        lower = r*prod(1+F(1,i*(i+1)) for i in p)*prod(F(j,j+1) for j in q)
        assert lower>1+F(c,N)
        print("floor(n*(lower-1))",int(N*(lower-1)))

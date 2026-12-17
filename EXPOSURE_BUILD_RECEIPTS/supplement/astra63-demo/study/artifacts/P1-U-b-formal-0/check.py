from math import comb, factorial
from fractions import Fraction as Q
T = 3401
def P(t):
    return sum(factorial(i)*t**(5-i) for i in range(5))
for r, floor in zip([550,624,625,851,852],[2661823,2008562,1999734,4638,-4190]):
    num = T**11*(P(T-1)-166-r)-(T-1)**6*(P(T)+406+r)**2
    den = T**6*(T-1)**6
    assert 10**7*num//den == floor
    print(r, floor)

# Through degree six: affine in rho,d, so check origin and basis.
for rho,d in [(0,0),(1,0),(0,1),(Q(1,3),Q(35,9))]:
    lo,hi = ([factorial(i) for i in range(7)] for _ in range(2))
    lo[4] -= rho
    hi[4] += rho
    lo[5] -= d
    hi[5] += d
    out = [sum(comb(n,k)*lo[k]-hi[k]*hi[n-k] for k in range(n+1))
           for n in range(7)]
    assert out == [0]*4+[1-3*rho,14-7*rho-3*d,145-19*rho-8*d]
    print(rho,d,out)

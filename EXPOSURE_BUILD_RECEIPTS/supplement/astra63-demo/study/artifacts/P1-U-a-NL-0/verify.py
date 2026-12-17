# Exact arithmetic cross-check; not used by Lean.
from fractions import Fraction as F
from math import comb, factorial
def Q(s):
    return sum(factorial(j)*s**(5-j) for j in range(5))
r,t=3400,3401
for d,m,L in [(550,0,26618),(624,0,20085),(625,0,19997),
              (550,22,20013),(550,23,19713),(851,0,46),(852,0,-42)]:
    k=F(m,1000)
    h=F(t**5,r**6)*(Q(r)-166-d-k*r)-(Q(t)+406+d+k*t)**2/t**6
    assert L < 100000*h < L+1
    print(d,k,h)
# At k=1/3, d enters only linearly through degree 6 (its square starts at 10).
for d in [0,1,F(35,9)]:
    k=F(1,3)
    p=[factorial(j) for j in range(7)]
    q=p[:]
    p[4]-=k; p[5]-=d
    q[4]+=k; q[5]+=d
    co=[sum(comb(n,j)*p[j]-q[j]*q[n-j] for j in range(n+1)) for n in range(7)]
    assert co==[0]*5+[F(35,3)-3*d,F(416,3)-8*d]
    print(d,co)

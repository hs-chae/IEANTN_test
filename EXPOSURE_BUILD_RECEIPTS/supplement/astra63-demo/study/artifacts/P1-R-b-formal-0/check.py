from fractions import Fraction as F
from math import comb, factorial

def P(z):
    return sum(factorial(i)*z**i for i in range(5))

for r, L in [(550,266182),(624,200856),(625,199973),(851,463),(852,-419)]:
    u,v = F(1,3401), F(1,3400)
    a,b = 166+r,406+r
    M = ((1+v)*(P(v)-a*v**5)-(P(u)+b*u**5)**2)/u**4
    assert L < 10**6*M < L+1
    print(r, M, L)

def terms(c,h,k):
    d = [0]*4+[c,h,k,0]
    p = [factorial(i)+d[i] for i in range(8)]
    q = [factorial(i)-d[i] for i in range(8)]
    return [sum(comb(i,j)*q[j]-p[j]*p[i-j] for j in range(i+1))
            for i in range(8)]

# Affine because the first perturbation has index four.
for c,h,k in [(0,0,0),(1,0,0),(0,1,0),(0,0,1)]:
    assert terms(c,h,k) == [0]*4+[1-3*c,14-7*c-3*h,145-19*c-8*h-3*k,
                                 1412-47*c-25*h-9*k]
crit = terms(F(1,3),F(35,9),F(968,27))
assert crit == [0]*7+[F(8788,9)]
print(crit)

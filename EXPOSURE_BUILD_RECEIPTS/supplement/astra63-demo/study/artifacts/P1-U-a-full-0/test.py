from fractions import Fraction as F
from math import comb
T = 3401
def Q(z,h):
    return z**5+z**4+2*z**3+6*z**2+24*z+h
for B,lo,hi in [(550,26618,26619),(600,22204,22205),(624,20080,20090),
                (625,19990,20000),(851,46,47),(852,-50,-30)]:
    D = F(T**5*Q(T-1,-166-B),(T-1)**6)-F(Q(T,406+B)**2,T**6)
    assert lo < D*100000 < hi
    print(B, D)
# post-shift coefficient of u^k from (1+w) w^i is binomial(k,i)
# grid also determines these polynomial identities (degree <= 2 per variable)
for c in range(3):
    for d in range(3):
        L=[1,1,2,6,24-c,120-d,720]
        U=[1,1,2,6,24+c,120+d,720]
        assert [sum(comb(k,i)*L[i]-U[i]*U[k-i] for i in range(k+1))
                for k in range(7)] == [0]*4+[1-3*c,14-7*c-3*d,145-19*c-8*d]

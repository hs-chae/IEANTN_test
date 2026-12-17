"""Exact exploratory endpoint checks, independent of the Lean proof."""
from fractions import Fraction as F
from math import comb

def coefficients(a,b):
    P=[1,1,2,6,24,b]
    return [sum(p*comb(11,k+4-i) for i,p in enumerate(P[:-1]+[a]) if i<=k+4)
            -sum(p*q*comb(10-i-j,k+4-i-j) for i,p in enumerate(P)
                 for j,q in enumerate(P) if i+j<=k+4) for k in range(13)]
for d in [0,112,132,950]:
    print(d,coefficients(112-d,129+d))

def y(t,a,b):
    v=t-1
    P=lambda x,c:x**5+x**4+2*x**3+6*x*x+24*x+c
    return F(P(v,a)*t**11-P(t,b)**2*v**6,t**6*v**6)
for m in [F(1,5),0]:
    for a,b in [(112,129),(129,112)]:
        d=next(d for d in range(2000) if y(4097,a-d,b+d)<=m)
        print(m,a,b,d)
for d in [950,1087,1088,1360,1361]:
    print(d,(10**6*y(4097,112-d,129+d))//1)

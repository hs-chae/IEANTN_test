"""Exact coefficient and endpoint cross-checks. No floating point."""
from sympy import symbols, Poly, Rational
s,L,U,c = symbols("s L U c")
t = s+1
def P(z,b):
    return z**5+z**4+2*z**3+6*z**2+24*z+b
D = t**11*P(s,L)-s**6*(P(t,U)**2+c*t**6)
coeff = [1-c,140+L-2*U-6*c,1070+11*L-12*U-15*c,
         3712+55*L-32*U-20*c,7606+165*L-56*U-15*c,
         11272+330*L-102*U-6*c,12308+462*L-U**2-68*U-c,
         9032+462*L,4313+330*L,1388+165*L,270+55*L,24+11*L,L]
assert Poly(D,s).all_coeffs()==coeff
assert all(v.subs({L:-100,U:129,c:0})<0 for v in coeff[1:])
for a in (0,Rational(1,3)):
    print(a, Poly(9*D.subs({c:1-3*a,L:117-a*s,U:124+a*t}),s).all_coeffs())
A=4096
for B,v in [(950,30103459),(1087,20065194),(1088,19991922),
            (1360,61936),(1361,-11336)]:
    d=(A+1)**11*P(A,112-B)-A**6*P(A+1,129+B)**2
    assert d*10**8//(A*(A+1))**6==v
    assert P(A,112-B-17)>0
    print(B,d,v)

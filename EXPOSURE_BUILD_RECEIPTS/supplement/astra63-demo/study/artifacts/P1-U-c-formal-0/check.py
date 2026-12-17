"""Exact tests in Q; no prime data or floating point."""
from fractions import Fraction as F

def P(u):
    return 1+u+2*u**2+6*u**3+24*u**4

def test(t,r,c):
    u,v=F(1,t),F(1,t-1)
    a,b=166+r,406+r
    # Values of f(z)/z at shifted and unshifted extremes
    lo=v*P(v)-a*v**6-c*v**5
    hi=u*P(u)+b*u**6+c*u**5
    raw=t**5*lo-t**6*hi**2
    D=v*((a-206)+(5*a-311)*v+(10*a-272)*v**2+
         (10*a-126)*v**3+(5*a-24)*v**4+a*v**5)
    Q=72*u+132*u**2+288*u**3+576*u**4
    H=1-D-c*(1+v)**5-Q-2*(b*u+c)*P(u)-(b*u+c)**2*u**4
    assert H==raw and lo>0
    return H

for r,c,k in [(550,0,266182),(624,0,200856),(625,0,199973),(550,F(1,50),206141)]:
    h=test(3401,r,c)
    assert k < 10**6*h < k+1
    assert h < test(F(6803,2),r,c) < test(10**9,r,c) < 1-3*c
    print(r,c,h)

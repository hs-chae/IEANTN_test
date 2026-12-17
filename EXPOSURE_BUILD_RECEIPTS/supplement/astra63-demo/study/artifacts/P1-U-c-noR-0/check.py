from fractions import Fraction as F
from math import comb
def P(z):
    return 1+z+2*z**2+6*z**3+24*z**4
def H(t,B,c=0):
    z,w=F(1,t),F(1,t-1)
    return ((1+w)*(P(w)-c*w**4-(166+B)*w**5)
              -(P(z)+c*z**4+(406+B)*z**5)**2)/z**4
for b,m in zip([550,624,625,851,852],[266182,200856,199973,463,-419]):
    assert m < 10**6*H(3401,b) < m+1
# Interpolation check on 17 points for polynomials of degree <=16
d=[1,140,1070,3712,7606,11272,12308,9032,4313,1388,270,24,0]
for w in range(17):
    R=(1+w)**5*P(F(w,1+w))
    assert sum(a*w**(4+i) for i,a in enumerate(d))==(1+w)**11*P(w)-R**2
for i in range(1,13):
    assert d[i]<166*comb(11,i-1)
def poly(b,q):
    L,U=166+b,406+b
    R=[1,6,16,28,51,34]
    return [a-L*comb(11,i-1)-2*U*(R[i-1] if i<=6 else 0)-q*comb(6,i)
            -U**2*(i==6) for i,a in enumerate(d) if i]
print(poly(624,F(1,5)))

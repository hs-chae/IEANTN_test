from fractions import Fraction as Q
from math import factorial

def P(u,k):
    return sum(factorial(i)*u**i for i in range(5))+k*u**5

def N(s,k):
    return s**5+s**4+2*s**3+6*s**2+24*s+k

def check(b,L,H,m,T=4097):
    u = Q(1,T)
    k,h = L-b,H+b
    D = (P(u/(1-u),k)/(1-u)-P(u,h)**2)/u**4
    den = T**6*(T-1)**6
    num = T**11*N(T-1,k)-(T-1)**6*N(T,h)**2
    assert D*den == num
    assert 0 < 10**6*num-m*den < den
    print(b,L,H,m)

for b,m in [(950,301034),(1087,200651),(1088,199919),(1360,619),(1361,-114)]:
    check(b,112,129,m)

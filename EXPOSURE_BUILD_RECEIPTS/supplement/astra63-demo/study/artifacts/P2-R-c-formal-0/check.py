"""Independent scalar and series checks; exact arithmetic in Q."""
from fractions import Fraction as R
from math import factorial, comb
def p(a,s):
    return a + sum(factorial(j)*s**(5-j) for j in range(5))
def d(b):
    s,t = 4096,4097
    return R(t**5*p(112-b,s),s**6)-R(p(129+b,t)**2,t**6)
for b,n in [(950,301034),(1087,200651),(1088,199919),(1360,619),(1361,-114)]:
    print(b,d(b))
    assert n < 10**6*d(b) < n+1

def coeff(c,d):
    def a(j,sign):
        return factorial(j)+sign*({4:c,5:d}.get(j,0))
    return [sum(comb(n,j)*a(j,-1)-a(j,1)*a(n-j,1)
                for j in range(n+1)) for n in range(7)]
for c,d0 in [(0,0),(1,0),(0,1),(R(1,3),R(35,9))]:
    h=coeff(c,d0)
    print(c,d0,h)
    assert h==[0]*4+[1-3*c,14-7*c-3*d0,145-19*c-8*d0]
assert h[-1]==R(968,9)

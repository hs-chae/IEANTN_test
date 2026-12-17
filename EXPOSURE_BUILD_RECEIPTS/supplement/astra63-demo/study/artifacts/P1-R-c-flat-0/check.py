from fractions import Fraction as Q
from math import factorial
u=Q(1,3400)
d=1+u
def P(z,h):
    return sum(factorial(i)*z**i for i in range(5))+h*z**5
for b in [550,624,625,851,852]:
    F=(d**5*P(u,-166-b)-d**4*P(u/d,406+b)**2)/u**4
    m=10**6*F//1
    assert m < 10**6*F < m+1
    print(b,m)
# [u^n] of (1+u)^a
def C(a,n):
    t=Q(1)
    for i in range(n):
        t=t*(a-i)/(i+1)
    return t
# [u^n] of u^4 M
def coef(n,a):
    def p(i,s):
        return factorial(i)+(s*a.get(i-4,0))
    return sum(p(i,-1)*C(5,n-i)-
               sum(p(j,1)*p(i-j,1) for j in range(i+1))*C(4-i,n-i)
               for i in range(n+1))
a={}
for n in range(8):
    m=coef(n,a)
    print(n,m)
    if n>=4: a[n-4]=m/3
    assert coef(n,a)==0

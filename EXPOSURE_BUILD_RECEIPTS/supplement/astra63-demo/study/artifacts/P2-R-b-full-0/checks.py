from fractions import Fraction as F
from math import comb

def P(z):
    return [1,1,2,6,24,z]

for B,m in [(950,30103),(1087,20065),(1088,19991),(1360,61),(1361,-12)]:
    s,t = 4096,4097
    def val(b,x):
        return sum(F(a,x**(k+1)) for k,a in enumerate(P(b)))
    H = t**5*val(112-B,s)-t**6*val(129+B,t)**2
    assert m < H*100000 < m+1
    print(B,m)

def p(j):
    return [1,1,2,6,24+F(j,3),120+F(35*j,9),720+j]
l,r = p(-1),p(1)
a = [sum(comb(k,i)*l[i] for i in range(k+1)) for k in range(7)]
b = [sum(r[i]*r[k-i] for i in range(k+1)) for k in range(7)]
assert a[:6]==b[:6] and sum(r)<880
assert a[6]-b[6]-F(880**2,10000)>25
assert F(27,10)**84>10**32
print(a,b)

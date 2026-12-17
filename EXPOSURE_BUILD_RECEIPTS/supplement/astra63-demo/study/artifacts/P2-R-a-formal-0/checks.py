"""Run with /usr/bin/python3. Only exact integer and rational arithmetic."""
from fractions import Fraction as F
from math import factorial as fac
Z = F(1,4097)

def P(z):
    return sum(fac(i)*z**i for i in range(5))

def M(b,a,c):
    # a and c are already evaluated at Z/(1-Z) and Z, resp.
    z=Z
    v=1-z
    h=c+b
    r=65*v**5+49*v**4+38*v**3+30*v**2+24*v
    H=72+132*z+288*z**2+576*z**3+2*h*P(z)+h**2*z**5
    m=1+z*(r+a-b)/v**6-z*H
    assert m == (P(z/v)/v+(a-b)*z**5/v**6-(P(z)+h*z**5)**2)/z**4
    return m

for b,op,target in [(950,1,'0.30103459'),(1087,1,'0.20065'),
                     (1088,-1,'0.2'),(1360,1,'0.00061'),(1361,-1,'0')]:
    assert op*(M(b,112,129)-F(target))>0
assert M(950,129,112)<F('0.313491')
print('unconditional tests passed')

def a(z):
    return sum(fac(i)*z**(i-5) for i in range(5,65))-z**59
def c(z):
    return a(z)+2*z**59+2*fac(65)*z**60
assert 4096**66*100 < 2**2048
w=Z/(1-Z)
assert 206+a(w)+sum((i-5)*(fac(i)-(i==64))*w**(i-5) for i in range(6,65))/(1-Z)<327
def lower(b):
    return M(b,a(w),c(Z))
def upper(b):
    return M(b,c(w),a(Z))

def show(n,k):
    s=str(n).zfill(k+1)
    return s[:-k]+'.'+s[-k:]
k=125
d=10**k
n=lower(950)*d//1
assert F(n,d)<lower(950)<upper(950)<F(n+1,d)
print('RH infimum 950: floor to',k,'places',show(n,k))
for q in (F(1,5),0):
    l,r=950*d,1500*d
    while r>l+1:
        i=(l+r)//2
        if lower(F(i,d))>q: l=i
        else: r=i
    assert lower(F(l,d))>q>upper(F(r,d))
    print('RH budget for',q,': floor to',k,'places',show(l,k))

# Identity after clearing v^6 is of degree at most 14 in z;
# test 15 distinct points exactly.
for j in range(15):
    z=F(j,16)
    v=1-z
    R=65*v**5+49*v**4+38*v**3+30*v**2+24*v
    H0=72+132*z+288*z**2+576*z**3
    assert v**6*(P(z/v)/v-P(z)**2)==v**6*(z**4-z**5*H0)+z**5*R

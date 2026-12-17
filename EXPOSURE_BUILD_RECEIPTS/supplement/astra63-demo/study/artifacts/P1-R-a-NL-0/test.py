from fractions import Fraction as F
def bound(B,A=3400):
    L,U=B+166,B+406
    assert L>=206 and U>=0 and A>0
    w,z=F(1,A),F(1,A+1)
    D=[L-206,5*L-311,10*L-272,10*L-126,5*L-24,L]
    Q=[72+2*U,132+2*U,288+4*U,576+12*U,48*U,U**2]
    b=1-sum(d*w**i+q*z**i for i,(d,q) in enumerate(zip(D,Q),1))
    assert b==(A+1)**5*(w+w**2+2*w**3+6*w**4+24*w**5-L*w**6)-(A+1)**6*(z+z**2+2*z**3+6*z**4+24*z**5+U*z**6)**2
    return b
for B in [40,550,624,625,626,627,852,853]:
    print(B,bound(B),float(bound(B)))
assert F(26618,100000)<bound(550)<F(26619,100000)
assert bound(624)>F(1,5)>bound(625)
assert bound(851)>0>bound(852)
# Coefficients through t^-2 at criticality, directly from binomial expansions
from math import factorial as fac, comb
b,c=F(1,3),F(35,9)
def coeff(b,c):
    lo,hi=([fac(j)+s*({4:b,5:c}.get(j,0)) for j in range(7)] for s in [-1,1])
    return [sum(comb(n,j)*lo[j]-hi[j]*hi[n-j] for j in range(n+1)) for n in range(7)]
assert coeff(0,0)==[0]*4+[1,14,145]
assert coeff(b,c)==[0]*6+[F(968,9)]
print('851:',bound(851))
print('checks passed')
for B,n in [(550,26618),(624,20085),(625,19997),(851,46),(852,-42)]:
    assert n<100000*bound(B)<n+1

from fractions import Fraction as F
def R(t,a):
    return t**5+t**4+2*t**3+6*t**2+24*t+a
def endpoint(T,B):
    return F(T**5*R(T-1,112-B),(T-1)**6)-F(R(T,129+B)**2,T**6)
for B,lo in [(950,301034597),(1087,200651947),(1088,199919227),(1360,619367),(1361,-113353)]:
    z=10**9*endpoint(4097,B)
    assert lo < z < lo+1
    print(B,lo,lo+1)


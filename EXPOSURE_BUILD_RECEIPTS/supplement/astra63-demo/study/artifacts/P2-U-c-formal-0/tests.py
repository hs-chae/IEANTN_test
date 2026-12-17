from fractions import Fraction as F

def H(u,t):
    return t**5+t**4+2*t**3+6*t**2+24*t+u

def D(B,c=0,t=4097):
    r=t-1
    L=max(206,B-112)
    U=B+129
    return (F(t**5,r**6)*H(-L-c*r,r)
            -F(1,t**6)*H(U+c*t,t)**2)

for B,m in [(950,301034),(1087,200651),(1088,199919),
            (1360,619),(1361,-114)]:
    assert m < 10**6*D(B) < m+1
    print(B,m)
assert 863 < 10**6*D(950,F(1,10)) < 864
for c in [F(1,4),F(33,100),F(333333,1000000)]:
    d=1-3*c
    T=max(4097,8194*(d-D(950,c))/d)
    assert D(950,c,T) >= d/2
    print(c,T)

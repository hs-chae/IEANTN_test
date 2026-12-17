from fractions import Fraction as F
def D(c,b,t=4097):
 w,z=F(1,t-1),F(1,t)
 return c*w*(1+w)**5-206*w-311*w**2-272*w**3-126*w**4-24*w**5+(2*b+72)*z+(2*b+132)*z**2+(4*b+288)*z**3+(12*b+576)*z**4+48*b*z**5+b*b*z**6

def P(a,s):
    return (s**5+s**4+2*s**3+6*s**2+24*s+a)/s**6
def direct(t,c,b):
    t=F(t)
    return t**5*P(-c,t-1)-t**6*P(b,t)**2
for B,k in [(950,30103),(1087,20065),(1088,19991),(1360,61),(1361,-12)]:
    c,b=B-112,B+129
    v=1-D(c,b)
    assert k<100000*v<k+(2 if B>=1360 else 1)
    print(B,v)
    for t in [4097,F(8195,2),8192,10**8]:
        assert v<=1-D(c,b,t)==direct(t,c,b)
        assert direct(t,F(t-1,3)-118,F(t,3)+123)>F(3,t)
        assert direct(t,F(t-1,3)-116,F(t,3)+125)<0

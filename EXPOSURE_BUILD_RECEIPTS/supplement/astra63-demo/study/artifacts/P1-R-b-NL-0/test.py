from fractions import Fraction as F
def check(t,a,b):
    u,z=F(1,t),F(1,t-1)
    def P(s): return 1+s+2*s**2+6*s**3+24*s**4
    q=72+2*b+(132+2*b)*u+(288+4*b)*u**2+(576+12*b)*u**3+48*b*u**4+b*b*u**5
    l=a*(1+z)**6-(206+517*z+583*z**2+398*z**3+150*z**4+24*z**5)
    c=1-u*(q+l)
    assert c==((1+z)*(P(z)-a*z**5)-(P(u)+b*u**5)**2)/u**4
    return c
for h in [550,624,625,626,850,851,852]:
    c=check(3401,166+h,406+h)
    print(h,c,c*10**6//1)

from fractions import Fraction as F
def H(t):
    return t**5+t**4+2*t**3+6*t**2+24*t
def E(a,b):
    t=a+1
    return F(t**5*(H(a)-166-b),a**6)-F((H(t)+406+b)**2,t**6)
for b in [550,624,625,851,852]:
    print(b,E(3400,b)*10**6//1)
def affine(a,b,k):
    return E(a,b+k*(a+1))+F((a+1)**5,a**6)*k
for n in [24,25,26]:
    print(n,affine(3400,0,F(n,100))*10**6//1)

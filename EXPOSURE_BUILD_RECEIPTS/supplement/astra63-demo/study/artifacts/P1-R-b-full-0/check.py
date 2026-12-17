from fractions import Fraction as F
from math import comb, factorial
def P(z,b):
    return sum(factorial(i)*z**i for i in range(5))+b*z**5
for d, k in zip([0,550,624,625,851,852],[751714,266182,200856,199973,463,-419]):
    z,u=F(1,3401),F(1,3400)
    h=((1+u)*P(u,-166-d)-P(z,406+d)**2)/z**4
    assert k<h*10**6<k+1
    print(d,h)
assert F(27,10)**84>10**32 and 30*10000**7<2**4000
c,d=F(1,3),F(35,9)
a=[1,1,2,6,24-c,120-d,719]
b=[1,1,2,6,24+c,120+d,722]
diff=[sum(comb(k,j)*a[j]-b[j]*b[k-j] for j in range(k+1)) for k in range(7)]
assert diff==[0]*6+[F(923,9)]
assert sum(b)<900 and sum(b[i]*b[7-i] for i in range(1,7))<2300
assert diff[6]-F(2300,10000)-F(900**2,10000**2)>100
print('checks passed')

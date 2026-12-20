"""Outward comparison values. No inputs from submissions or scoring."""
from fractions import Fraction as F
from math import isqrt,factorial
import json
Q=10**65
def up(x):
 x=F(x)
 if x<=0:raise ValueError('positive required')
 n=-(-x.numerator*Q//x.denominator)
 return F(n,Q)
def expneg(x):
 # exp(-x) <= reciprocal of truncated positive series, then 12 exact squarings rounded up
 if not 0<x<=4096:raise ValueError('argument')
 y=F(x)/4096
 r=up(1/sum(y**j/factorial(j)for j in range(52)))
 for _ in range(12):r=up(r*r)
 return r
def calc(group,t,k):
 a=F(t,3 if group=='R' else 2)
 if group=='U':
  z=F('0.8476836')
  low=F(isqrt(t*Q*Q),Q)
  s=low+F(1,Q)
  f=F('9.22023')*t*s*expneg(z*low)
  tail=2*s/(z-4/low)
  b=F('0.97')
 else:
  w=group=='W'
  z=F(1,12 if w else 2)
  f=(7*t+F('.0016')*t*t if w else F('.04')*t*t)*expneg(z*t)
  tail=1/(z-F(2,t))
  b=F(8,9) if w else F(1,3)
 p=f*t**k*(1+1/(b*t))+5*t**(k+1)*expneg(t-a)
 m=f*t**k*(1+tail)
 return [str(-(-x.numerator*10**10//x.denominator))+'e-10' for x in (p,m)]
if __name__=='__main__':
 print(json.dumps({u:calc(u,t,k)+calc(u,v,k)for u,k,t,v in [('U',6,1460,3400),('W',7,156,410),('R',9,37,81)]},indent=1))

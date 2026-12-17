"""Independent finite-difference check and exact endpoint for the signed shift."""
from fractions import Fraction as F
from math import factorial
import json
def p(s,a):return sum(F(factorial(i),s**(i+1)) for i in range(5))+F(a,s**6)
def lower(t,m,b):return t**5*p(t-1,m)-t**6*p(t,b)**2
def polynomial(t,m,b):
 u=F(1,t-1);z=F(1,t)
 return 1+sum((a+c*m)*u**i for i,(a,c) in enumerate(zip([206,311,272,126,24,0],[1,5,10,10,5,1]),1))-sum(y*z**i for i,y in enumerate([72+2*b,132+2*b,288+4*b,576+12*b,48*b,b*b],1))
v=[]
for t,m,b in [(3401,-716,956),(4097,-838,1079)]:
 # After multiplication by t^6(t-1)^6 both expressions have degree <=16.
 for s in range(2,20):
  if lower(s,m,b)!=polynomial(s,m,b):raise ValueError(s)
 q=lower(t,m,b)
 if q<=F(1,5):raise ValueError(t)
 v.append(dict(t=t,numerator=q.numerator,denominator=q.denominator,floor12=int(q*10**12)))
print(json.dumps(v,indent=1))

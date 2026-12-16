"""Rational arithmetic for the analytic join. See verification note for statements and domains."""
from math import factorial as f,comb
from fractions import Fraction as F
import json
def need(b):
 if not b:raise ArithmeticError
def exp(x):
 x=F(x)
 need(0<x<=80)
 s=sum(x**j/f(j) for j in range(201))
 return s,s+2*x**201/f(201)
def P(t):
 return sum(F(f(j),1)/t**j for j in range(16))
def B(t):
 return P(t)+2*f(15)/t**15
# Ei(s) = gamma + log(s) + sum s^k/(k*k!), at s=30
s=F(30)
v=sum(s**j/(j*f(j)) for j in range(1,161))
need(exp(3)[1]<30<exp(4)[0])
need(P(s)<s*(v+3)/exp(s)[1])
need(s*(v+5+2*s**161/(161*f(161)))/exp(s)[0]<B(s))
need(3*(1-F(16,30))>1)
a=[f(i) for i in range(16)];a[-1]*=3
coeff=[sum(comb(j,k)*f(k) for k in range(min(j,15)+1))-sum(a[k]*a[j-k] for k in range(max(0,j-15),min(j,15)+1)) for j in range(31)]
need(coeff[:5]==[0,0,0,0,1] and min(coeff[5:12])>0)
need(coeff[12]+sum(F(min(0,coeff[i]),31**(i-12))for i in range(13,31))>0)
# Polynomial bound keeps j<=11. pi>25/8 follows e.g. from Machin's identity.
need(4*(4*(F(1,5)-F(1,375))-F(1,239))>F(25,8))
z=F(87,2)
need(exp(31)[1]<120000*(30<<23) and exp(z)[1]<10**19)
need(exp(1)[1]<F('1.65')**2)
need(F(31,30)*(F('1.95')+F('3.9')/30+F('19.5')/900)*F('1.65')<F('3.61'))
need((2*B(z)+z**2/(25*exp(z/2)[0])+F('1.65'))/25<F('0.15'))
def passes(k,t,mult,pow_):
 need(2*(pow_+7)<t)
 return sum(F(coeff[i+4])/t**i for i in range(k+1,8))>mult*t**pow_/exp(t/2)[0]
need(passes(0,F(31),F('3.61'),4))
need(passes(0,z,F('.15'),6))
rows=[]
for k in range(7):
 for i in range(435,1201):
  if passes(k,F(i,10),F('.15'),6):
   rows.append(dict(through=k,start=str(F(i,10))));break
need(len(rows)==7)
print(json.dumps(dict(coefficients=coeff[4:12],RH=rows),indent=1))


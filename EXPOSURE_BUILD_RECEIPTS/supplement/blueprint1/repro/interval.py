"""Independent comparisons. Ratio is t^5 times the count divided by z. Exact rationals only."""
from fractions import Fraction as F
from math import isqrt
import json
S=1<<240
def need(c):
 if not c:raise ValueError('interval proof')
def ceil(n,d):return -(-n//d)
def sqrt_bounds(q):
 i=isqrt((q.numerator*S*S)//q.denominator)
 need(F(i,S)**2<=q<F(i+1,S)**2)
 return F(i,S),F(i+1,S)
def exp_minus(x):
 # e^-x <= (1+x/2^96)^-2^96. Round each operation upward.
 need(0<x<=3000)
 d=(1+x/(1<<96))
 n=ceil(S*d.denominator,d.numerator)
 for k in range(96):n=ceil(n*n,S)
 return F(n,S)
def atan(x,n):return sum(F((-1)**i,2*i+1)*x**(2*i+1)for i in range(n))
pi0=16*atan(F(1,5),32)-4*atan(F(1,239),11)
need(pi0>F('3.141592653589793238462643383279'))
def box(t,arm):
 t=F(t);a=1/t**4
 # 1 - s <= 1/(1+s) <= 1-s+s^2, s=log(1+u)/t. Integrate the alternating bounds.
 low=1-a/(2*t)+a*a/(6*t)-a**3/(12*t)
 high=1-a/(2*t)+a*a/(6*t)+a*a/(3*t**2)
 if arm=='U':
  l,h=sqrt_bounds(t)
  need(t>=200 and F('0.84768363')*l>11)
  err=F('9.2211')*(2+a)*t**5*h*exp_minus(F('0.84768363')*l)
 else:
  need(t>=40 and arm=='R')
  err=(1+(1+a/2)*(1+a/t))*t**6*exp_minus(t/2)/(8*pi0)
 need(err>0 and low<high<1)
 return low-err,high+err
def edge(arm):
 # An achieved sufficient threshold, no claim of minimality.
 l,h=(3000,3500) if arm=='U' else (40,45)
 scale=1000000;l*=scale;h*=scale
 while l+1<h:
  m=(l+h)//2
  if box(F(m,scale),arm)[0]>=F(1,2):h=m
  else:l=m
 need(box(F(h,scale),arm)[0]>=F(1,2))
 return str(h//scale)+'.'+str(h%scale).zfill(6)
def val(q):
 x=q*10**42;return x.numerator//x.denominator
def record():
 y={}
 for arm in ['U','R']:
  t=edge(arm);v={}
  for a in [t,'4000']+(['100','400']if arm=='R'else []):
   l,h=box(a,arm);v[a]=[val(l),val(h)+1]
  y[arm]=dict(half=t,scale=10**42,brackets=v)
 return y
if __name__=='__main__':print(json.dumps(record(),sort_keys=True,indent=1))

"""Independent upper arithmetic for 9c7202 R1, with C4's 6e-30 residual, including thesis sensitivity."""
from fractions import Fraction as F
import json
S=1<<200
B=1<<68
def need(b):
 if not b:raise ArithmeticError('domain')
def div(a,b):return (a+b-1)//b
def upper(x):
 return div(x.numerator*S,x.denominator)
def expneg(x):
 # e^-x <= (1+x/B)^-B ; first upper dyadic then 68 upward squares.
 need(0<=x<256)
 t=div(S*B*x.denominator,B*x.denominator+x.numerator)
 for _ in range(68):t=div(t*t,S)
 return t
def sums(t,R):
 a=b=0
 for i in range(2872,8001):
  w=F(1000*i+963,100000)
  u=t-F(2901,1000)*w
  need(u>0)
  factor=2-int(i==2872)
  a+=factor*div(upper(w**3*t/u)*expneg(w+u/(R*w)),S)
  b+=factor*div(upper(w**2)*expneg(w+F(t)/(R*w)),S)
 return [F(v*20001,2*10**6*S)for v in [a,b]]
def D(t,R,params):
 a,b=sums(t,R);c,d=sums(t-1,R)
 for U,V in params:
  def E(x,y):return F(10006,10000)*(U*x+V*y+F(6,10**30))
  s=t**4*(F(2001,1000)*E(a,b)+F(10005,10000)*E(c,d))
  m=10**14;z=div(s.numerator*m,s.denominator)
  yield dict(t=t,R=str(R),U=str(U),V=str(V),ceil14=z,positive=z*t<(t+14)*m,above_one=z*t<14*m)
def main():
 old=(F('17.4194'),F('5.2954'))
 variants=[(F('12.45321'),F('3.86894')),(F('12.4351'),F('3.869')),old]
 ratios=[]
 for t in (2662,2728,4000):ratios+=list(D(t,F('4.896'),variants))
 ratios+=list(D(3199,F('5.5666305'),[old]))
 need(ratios[0]['positive']and ratios[1]['positive']and ratios[5]['positive']and ratios[6]['above_one']and ratios[9]['positive'])
 need(F('12.45321')-F('12.4351')>F('3.869')-F('3.86894'))
 print(json.dumps(ratios,sort_keys=True,indent=2))
if __name__=='__main__':main()

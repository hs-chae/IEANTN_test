"""Recheck scalar constants of manuscript 7f5914 A2/R2 without Decimal log or floating point."""
from fractions import Fraction as F
from math import factorial
import json
S=1<<80
def need(v):
 if not v:raise ArithmeticError('scalar check')
def e(x):
 need(0<=x<51)
 v=sum(F(x**k,factorial(k))for k in range(156))
 return v,v+2*F(x**156,factorial(156))
def log(u):
 k=u.bit_length()-1
 def a(x,y):
  z=F(x-y,x+y)
  need(0<=z<=F(1,3))
  v=sum(2*z**i/i for i in range(1,59,2))
  hi=v+2*z**59/(59*(1-z*z))
  return (v*S).__floor__(),(hi*S).__ceil__()
 l,h=a(u,1<<k);L,H=a(2,1)
 return l+L*k,h+H*k
def mobile():
 # Independent prime strikes, exponents >=2 excluded. Sum the original definition at all knots.
 n=3155;mu=[1]*(n+1);used=set()
 for p in range(2,n+1):
  if p in used:continue
  for j in range(p,n+1,p):mu[j]*=-1;used.add(j)
  for j in range(p*p,n+1,p*p):mu[j]=0
 logs=[(0,0)]+[log(i)for i in range(1,n+1)]
 best=(0,0)
 slope=mslope=0
 for y in range(1,n+1):
  l,h=logs[y];d=mu[y]
  slope-=(-S*d)//y
  mslope+=(d*(l if d>0 else h))//y
  a=-(-(slope*(h if slope>=0 else l))//S)-mslope
  best=max(best,(a,y))
 need(100*best[0]<101*S)
 return list(best)
def up(v):return (v*10**24).__ceil__()
def main():
 D=F('.016');A=F('1.01');C=A*D+F('.011')/30
 H=3*10**12
 need(e(F('28.729'))[1]<H<e(F('28.730'))[0])
 # Bound on Y^{-D}.
 need(e(F('31.21'))[1]<12*H and e(D*F('31.21'))[0]*F('.608')>1)
 g=sum((-D)**i/factorial(i)*sum(w*F(30**(i+j+1),i+j+1)for j,w in enumerate([(1+30*D)**2,-2*D*(1+30*D),D**2]))for i in range(9))*(A/30)**2
 need(g<F('.04335'))
 c=2*C/(30*(F('.5')-D))+1/(900*(1-D))+F('.04335')-C*C*F('.99999')/D
 m=C*C*F('63.5')+max(F(0),c)*F('.608')+F(1,10**12)
 need(m<F('.0355')and (m*F('63.5')-1)*F('4.41')<F('5.6'))
 need(F('4.14')*(1+F(1,12*H))+F('6.27')/24<F('4.41')-F('.0001'))
 need(F('1.1')*4000*F('.01')*12+1<e(F(7))[0])
 bmax=70+F('2.63')*50
 need(F('1.10')*F('5.6')*e(1+F('.045')*bmax)[1]<200000)
 need(F('.004')*F('2.1')*200000/(H//20)<F('.06')**2*F('3.14')*F('.002')**2)
 need(F('.55')*F('5.6')+F('.03')<F('3.14'))
 L=F('28.730');b=70+F('2.63')*L
 need(F('5.567')*F('28.729')**2>4580)
 need(F('2.63')*(F(1,145)+F('.008')+1/(1650-bmax))<F('.043'))
 t=1759
 r=(t-b)/(F('5.567')*L)-1-F('.008')*b
 Z=b*t/(2*e(r)[0]*(t-b)*H*(F('.957')-F(t,4580)))
 need(Z<F('1.674e-14'))
 need(F('6.431')*3101/e(F(50))[0]+F('1e-21')<F('5e-18'))
 bound=(3+F('3.2')/1760)*(F('2.01')*1760**4*Z+3101**4*F('6e-18'))
 need(bound<F('.98'))
 print(json.dumps(dict(mobius_ceil80=mobile(),scale=10**24,ramp=up(g),moment=up(m),Z=up(Z),allowance=up(bound)),sort_keys=True))
if __name__=='__main__':main()

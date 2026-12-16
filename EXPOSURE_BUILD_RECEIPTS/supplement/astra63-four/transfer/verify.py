"""Rational replacement for the finite li-to-pi step used in the two continuation arguments."""
import json,sys
from math import factorial as fac,isqrt
from fractions import Fraction as Q
from pathlib import Path
def need(ok,where):
 if not ok:raise ValueError(where)
def scale(x):
 return int(x*10**20)
def bounds(x,y):
 need(0<x<y,'positive ordered interval')
 return [scale(x),scale(y)+1]
def series(x):
 z=(x-1)/(x+1)
 need(0<=z<=Q(1,3),'log reduction')
 a=sum(2*z**k/k for k in range(1,64,2))
 return a,a+2*z**65/(65*(1-z*z))
def ln(x):
 x=Q(x)
 need(x>=1,'log domain')
 k=0
 while x>=2:x/=2;k+=1
 a,b=series(x);c,d=series(Q(2))
 return Q(scale(a+k*c),10**20),Q(1+scale(b+k*d),10**20)
def exp(x):
 x=Q(x)
 need(0<x<=15,'exp domain')
 y=sum(x**j/fac(j) for j in range(151))
 return y,y+2*x**151/fac(151)
def li_terms(x):
 need(7<x<8,'Ei series')
 return sum(x**j/(j*fac(j))for j in range(1,151))
def integral(a):
 # Integrate the exponential polynomial termwise. Bound its tail uniformly.
 lo,hi=ln(Q(30,a))
 s=Q(1,a)-Q(1,30)+sum(Q(30**(j-1)-a**(j-1),(j-1)*2**j*fac(j))for j in range(2,151))
 return s+lo/2,s+hi/2+Q(2*15**151,a*fac(151))
def run():
 primes=[n for n in range(2,1501) if all(n%k for k in range(2,isqrt(n)+1))]
 need(len(primes)==239,'prime count')
 l,h=ln(1500)
 need(7<l<h<8,'log endpoint')
 theta=[ln(p) for p in primes]
 d0=1500-sum(b for a,b in theta)
 d1=1500-sum(a for a,b in theta)
 need(0<d0<d1,'theta endpoint')
 low=ln(l)[0]+li_terms(l)-len(primes)-d1/l
 high=1+ln(h)[1]+li_terms(h)+2*h**151/(151*fac(151))-len(primes)-d0/h
 need(3<low<high<5,'constant sign')
 e0,e1=exp(15)
 gap0=integral(8)[0]-2*e1*Q(7,6)/900
 gap1=integral(7)[1]-2*e0*Q(7,6)/900
 need(32<gap0<gap1<34,'counterexample and allowance')
 need(ln(2)[0]>Q(30,44),'number of prime powers')
 m=Q('1.94')+sum(1/exp(15-Q(30,j))[0]for j in range(3,7))+44/exp(15-Q(30,7))[0]
 combined=m+(5+Q('1.95')*34)*30/e0
 need(m<Q('1.948438') and combined<Q('1.9491'),'new constant')
 need(e0**2>10**7 and e1**2<10**19,'domain')
 need(exp(Q(1,2))[1]*Q(31,30)*(Q('1.95')+Q('3.9')/30+Q('19.5')/900)<Q('3.61'),'loss')
 return dict(scale=10**20,pi1500=len(primes),correct_additive_constant=bounds(low,high),
             excess_at_log30=bounds(gap0,gap1),theta_upper=scale(m)+1,combined_upper=scale(combined)+1)
if __name__=='__main__':
 actual=json.dumps(run(),sort_keys=True,indent=2)+'\n'
 if sys.argv[1:]==['--show']:sys.stdout.write(actual)
 else:
  need(len(sys.argv)==1,'options')
  need(actual==Path(__file__).with_name('result.json').read_text(),'receipt')
  print('Rational finite transfer checks passed.')

"""Independent upper enclosures of the leading U and W submitted scalar budgets.
   Quadrature with outward fixed rational endpoints, Decimal only for scalar transcendentals.
   No imports from researchers. See math/CHARGES.md for hypotheses."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from decimal import Decimal as D,localcontext,ROUND_FLOOR,ROUND_CEILING
from functools import lru_cache
def upper(x,n=25):
 y=10**n
 return F(-(-x.numerator*y//x.denominator),y)
def show(x):
 n=10**25
 s=str(int(upper(x)*n)).zfill(26)
 return s[:-25]+'.'+s[-25:]
@lru_cache(None)
def exp(x,up=True):
 with localcontext() as c:
  c.prec=49;c.rounding=ROUND_CEILING if up else ROUND_FLOOR
  r=(D(x.numerator)/D(x.denominator)).exp()
  return F(r.next_plus() if up else r.next_minus())
def ua(t):
 # F, monotone left sums with upper endpoint charges. lo is strictly below log(3e12).
 lo=F('28.7296334')
 def K(L,b):
  # exp(-v - b*w/v) w^6 has fixed-v optimum at 6v/b.
  # In moving v, use sqrt(b*t) for fixed t and the left endpoint once 6v/b >= t.
  need(b*t>36,'monotonic switch')
  if L*L<b*t:
   from math import isqrt
   y=F(isqrt(b.numerator*t*10**60//b.denominator),10**30)
   return 2*t**6*exp(-2*y)
  w=max(t,6*L/b)
  return 2*w**6*exp(-L-b*w/L)
 rows=[(lo,341),(29,340),(30,339),(32,337),(34,337),(36,336),(38,335),(40,331),(50,329),(60,326),(80,325)]
 best=max(K(F(l),F(b,1000)) for l,b in rows)
 heavy=best*F(13,20)
 cap=F('.0011')if t==1460 else F('1.4e-10')
 light=cap/(25 if t==1460 else 8)
 r=[F(0),F(0)];tail=F(0);count=0
 for L,A,b in [(lo,93,F(1)),(F(93),136,F('.7'))]:
  def den(h):return 210*h**3*t**7*exp(4*b-b*t/h)/(t-4*h)
  tail+=upper(den(F(A))*exp(F(-A)),44)
  while L<A:
   count+=1
   H=min(L+F(1,50),F(A))
   mass=(H-L)*exp(-L)
   tail+=upper(mass*den(H),44)
   if A==136:
    tail+=upper(160*K(L,F('.223')),44)
   else:
    if H==93:mass+=exp(-H)
    for b0,n in [(325,1),(433,2),(500,4),(600,83),(750,410),(816,14999500)]:
     B=F(b0,1000)
     w=max(F(t),6*H/B)
     v=2*w**6*exp(-B*w/H)
     for i,c in enumerate([cap,light]):
      r[i]+=upper(mass*n*min(c*exp(H),v),44)
   L=H
 charge=max(best+r[1],heavy+r[0])+tail
 need(charge<F('.198235625'if t==1460 else '1.276479e-8'),'U envelope')
 return dict(cells=count,single=show(best),other=show(r[1]),ordinary=show(r[0]),tail=show(tail),upper=show(charge))
def power(a,k):
 # unique ceiling for a^(-k/1000), without exponentiation of approximate real numbers
 h=10**48
 v=pow(a,k)
 goal=h**1000
 with localcontext() as c:
  c.prec=65
  z=int(D(h)*(D(a)**(-D(k)/1000)))
  if (z+1)**1000*v<goal:z+=1
  if z**1000*v>=goal:z-=1
 need(z**1000*v<goal<=(z+1)**1000*v,'root')
 return F(z+1,h)
def hinge(k):
 t=4*10**12
 x=6*t
 n=t*1450000000
 b=1-F(k,1000)
 def L(z):return F('.255')/z+F('.0016')*((5*z-1)**2+1)/z**3
 I=power(n,k)*(61028000+F('.97')*n/t*(F('.135')*(L(b)-L(1))+F(3420*n,x*x)*(L(b+1)-L(2))))
 I+=power(x,k)*(4 if k<720 else F('2.3'))
 return upper(I*F('.813')*(F('1.201')+1/(1-F('1.44')*b)),36)
def wa():
 nodes=[F(k,2000) for k in range(1440,1812)]+[F(11,12)]
 w=[hinge(k)for k in range(440,812)]
 out={}
 for t,c in [(108,12012),(110,9875),(115,6508),(120,4664),(156,F('874.21733')),(410,F('.00038967020'))]:
  prev=F(0);total=0
  for u,a,b in zip(w,nodes,nodes[1:]):
   high=(exp((b-1)*t)-exp((a-1)*t,False))/(b-a)
   low=(exp((b-1)*t,False)-exp((a-1)*t))/(b-a)
   need(low>prev,'convexity')
   total+=u*(high-prev)
   prev=low
  value=(total*F('1.000001')+F(t*t,50)*exp(-F(7*t,25)))*t**7
  need(value<c,'W envelope')
  out[str(t)]=show(value)
 return out
if __name__=='__main__':
 o=dict(UA={str(t):ua(t) for t in (1460,3400)},WA=wa())
 print(json.dumps(o,indent=1))

"""Directed comparison of half-ray constants without conflating tiny losses.
M(T) is the mean of 1/(1+log(1+u)/T) for 0<=u<=T^-4.
M(T)-q denotes exact loss q. M(T)-qE uses q*T^6 exp(-T/2).
M(T)-S uses Schoenfeld with both exact endpoints. B uses the paired-zero formula.
The printed name is part of the input, never an instruction for eval.
"""
from fractions import Fraction as F
from functools import lru_cache,total_ordering
from decimal import Decimal as D,localcontext
import re
def require(c):
 if not c:raise ArithmeticError('unresolved symbolic order')
@lru_cache(None)
def mainterm(t):
 # 1/(1+log(1-u)/t)=sum c_j u^j. All c_j positive. At 1/2 the
 # sum is <2, so at h=t^-4 the tail from n is <2(2h)^n.
 h=F(1,t**4);n={100:125,400:95,4000:68}[t]
 c=[F(1)]
 for i in range(1,n):c.append(sum(c[i-j]/j for j in range(1,i+1))/t)
 m=sum(a*(-h)**j/(j+1)for j,a in enumerate(c))
 r=2*(2*h)**n
 return m-r,m+r
class Box:
 def __init__(self,x,b=None):
  self.l=F(x);self.h=F(x if b is None else b);require(self.l<=self.h)
 def __add__(self,v):
  v=asbox(v);return Box(self.l+v.l,self.h+v.h)
 __radd__=__add__
 def __sub__(self,v):
  v=asbox(v);return Box(self.l-v.h,self.h-v.l)
 def __rsub__(self,v):return asbox(v)-self
 def __mul__(self,v):
  v=asbox(v)
  bounds=[a*b for a in (self.l,self.h)for b in (v.l,v.h)]
  return Box(min(bounds),max(bounds))
 __rmul__=__mul__
 def __truediv__(self,v):
  v=asbox(v);require(v.l>0);return self*Box(1/v.h,1/v.l)
 def __rtruediv__(self,v):return asbox(v)/self
 def fn(self,name):
  # Bracket the input before correctly rounded Decimal transcendental calls.
  with localcontext()as ctx:
   ctx.prec=125
   def end(x,d):
    y=D(x.numerator)/D(x.denominator)
    return d(getattr(d(y),name)())
   return Box(end(self.l,D.next_minus),end(self.h,D.next_plus))
def asbox(x):return x if isinstance(x,Box)else Box(x)
def atan(d,n):return sum(F((-1)**i,(2*i+1)*d**(2*i+1))for i in range(n))
pi=Box(16*atan(5,96)-4*atan(239,31),16*atan(5,97)-4*atan(239,32))
def magnitude(t,w):
 h=F(1,t**4)
 y=Box(t).fn('ln');v=F(t,2)-y;u=(2*pi).fn('ln')
 if w=='D':
  g=4*y;L=v+Box(10).fn('ln')
  return (F(1,5)*t+2*L/pi+2*((L-u)*(L-u)-(g-u)*(g-u))/(pi*pi)+F('1.2')*g+5)/(t*t)
 if w=='K':
  l=v+u
  return (F('1.415')*(v*v/(2*pi)+l/pi)+F('.71')*(F('1.32')*l/pi+12*y/pi)+F('2.01')*t/(2*pi)+F('.6'))/(t*t)
 if w=='C':
  a=v+(10/pi).fn('ln')
  return (F('2.00001')*(F('.1571')*t+(a*a-a/3)/(2*pi))+F('.001'))/(t*t)
 if w=='G':return (1-y/t)*(1+h)/(4*pi)
 if w in 'LP':return (1-y/t)*F('.07959' if w=='L' else '.07958')
 if w=='H':return (1+Box(1+h).fn('sqrt')*(1+h/t))/(8*pi)
 if w=='S':return (t+Box(1+h).fn('sqrt')*(t+Box(1+h).fn('ln')))/(8*t*pi)
 if w=='B':
  y=Box(t).fn('ln');L=F(t,2)-y;u=(2*pi).fn('ln');d=4*y-u
  return (t/pi+F('2.01')*(L+u)/pi+2*(L*L-d*d)/(pi*pi)+F('3.1')*d/pi+2)/(t*t)
 return Box(F(w[:-1]))
def weak(t,w):
 require(t in [400,4000])
 exp=lambda a:Box(-F(a)*t).fn('exp')
 y=exp(F(1,12));a=2*t**4
 if w=='W':return (a+1)*F('.0006')*y
 if w=='W1':return (a+1)*F('.000633')*y
 if w=='W2':return F('2.00001')*t**4*(F('.0003202')*t/(t-89)*y+F('.02')*t*t*exp('.2'))
 if w=='W3':return (a+2)*F('.000296')*t/(t-97)*y
 if w=='W4':return (a+1)*(F('.000321')*t/(t-92)*y+F('.008')*t*t*exp('.2'))
 if w=='W5':return F('2.001')*t**4*(F('7.1')*t*exp('.25')+F('.02')*t*t*exp('.2')+F('11.1')*exp('.15')+F('.123')*exp('.12')+F('.0087')*exp('.10')+F('.00149')*exp('.09')+F('.00062')*y)
 if w=='W6':return F('2.000001')*t**4*(F('.000322')*t/(t-94)+F('.00001'))*y
 if w=='W7':return F('2.001')*t**4*F('.000114')*t/(t-84)*y
 if w=='W8':return (a+2)*(F('.000347')*t/(t-91)*y+F('.02')*t*t*exp('.25'))
 if w=='W9':return (a+1)*F('.0003201')*t/(t-91)*y
 if w=='W10':return (a+2)*((F('.000321')*t/(t-91)+F('1e-8'))*y+F('.53')*(F(t,12)+24)**2*exp('.18'))
 if w=='W11':return (a+2)*F('.00060')*y
 if w=='W12':return (a+1)*F('.00035')*t/(t-100)*y
 raise ValueError(w)
pat=r'M\((100|400|4000)\)-([SHBDKCGPL]|W(?:[1-9]|1[0-2])?|[0-9]+(?:[./][0-9]+)?(?:e-[0-9]{1,3})?E?)'
@total_ordering
class Symbol:
 def __init__(self,s):
  self.s=s;match=re.fullmatch(pat,s);require(match)
  t,w=match.groups();t=int(t)
  error=weak(t,w) if w.startswith('W')else Box(F(w))if w[-1]not in 'SHBDKCGPLE'else magnitude(t,w)*t**6*Box(-t//2).fn('exp')
  r=Box(*mainterm(t))-error
  require(0<error.l and 0<r.l<=r.h<1)
  self.l,self.h=r.l,r.h
 def __str__(self):return self.s
 def __eq__(self,b):return isinstance(b,Symbol) and self.s==b.s
 def __lt__(self,b):
  if self==b:return False
  z=b if isinstance(b,Symbol)else asbox(b)
  require(self.h<z.l or self.l>z.h);return self.h<z.l
@lru_cache(None)
def sym(s):return Symbol(s)
def tex(s):
 t,w=re.fullmatch(pat,s).groups()
 if w.startswith('W') or w in list('SHBDKCGPL'):return 'M('+t+')-E_{'+w+'}('+t+')'
 q=w.removesuffix('E')
 if 'e-' in q:q=q.split('e-')[0]+r'\cdot 10^{'+q.split('e-')[1]+'}'
 return 'M('+t+')-'+q+(r'\cdot '+t+'^6 e^{-'+str(int(t)//2)+'}'if w.endswith('E')else '')

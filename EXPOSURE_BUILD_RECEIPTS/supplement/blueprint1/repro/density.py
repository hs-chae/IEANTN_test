"""Independent integer upper sums for the anonymous density submission.
Separate the cited .204 cutoff from the coordinator's .179 robustness check.
The Cauchy/explicit-formula proof and bibliographic premises are in REPORT.html.
"""
from fractions import Fraction as F
from functools import lru_cache
import sys,json
def need(c):
 if not c:raise ArithmeticError('density certificate')
Q=2**192
def up(a,b):return -(-a//b)
def ceil(q):return up(q.numerator,q.denominator)
def mul(x,y):return up(x*y,Q)
def powup(a,n):
 v=Q
 while n>0:
  if n&1:v=mul(v,a)
  n//=2;a=mul(a,a)
 return v
@lru_cache(None)
def neg(x):
 need(0<=x<=150)
 # e^-x <= (1 + x/2^64)^-2^64.
 k=2**64
 return powup(ceil(Q/(1+F(x)/k)),k)
def pos(x):
 # e^x <= (1 - x/2^64)^-2^64
 k=2**64
 return powup(ceil(Q/(1-F(x)/k)),k)
@lru_cache(None)
def jumps(mode,cut,U):
 v=[];last=0
 for j in range(cut,890 if mode else 770):
  d=F(j+1,1000)
  if mode:
   a,b=(F(54,100),F(47,100))if j<350 else (F(47,100),min(F(38,100),max(F(1,100),F(4,5)*(F(84,100)+F(13,10*U)-d))))
   top=1-F(23,100)*b
   m=2*b*((2*a-b)*(1/(a+d)-F(1,4)+F(45,100*U))**2-F(1,4)+F(36,100*U))
  else:
   a=F(48,100);b=min(F(36,100),F(64,100)-F(74,100)*d)
   top=F(1001,1000)
   m=2*b*((2*a-b)*(1/(a+d)-F(1,4))**2/F('1.04')-F(1,4))
  if m<=0 or top//m>2000000:break
  v.append((j,max(0,top//m-last)))
  last=max(last,top//m)
 j=v[-1][0]+1
 need(j==({30:879,32:876,35:872,40:867,50:859,70:851,140:841}[U]if mode else 770))
 return [(i,n)for i,n in v if n>0],j
def row(t,mode,cut):
 total=0
 caps=[30,32,35,40,50,70,140]
 for i in range(287,1400):
  L=F(i+1,10);U=next(u for u in caps if L<=u)
  v,j=jumps(mode,cut,U)
  r=neg(F(t,1000)/L)
  def peak(b):
   if t*b>=4000*L:return t**4*powup(r,b)
   return ceil((4000*L/b)**4*neg(4))
  w=sum(c*peak(b)for b,c in v)
  w+=ceil((18 if mode else 21)*L**3*t/(t-3*L)*mul(pos(F(3*j,1000)),peak(j)))
  if mode:
   left=F(2872963,100000)if i==287 else F(i,10)
   # Upper bound on the mass using exp(-left) and 1-exp(left-L).
   mass=mul(neg(left),Q-Q*Q//pos(L-left))
  else:mass=ceil(F(96,1000)*neg(F(i,10)))
  total+=2*mul(w,mass)
 # Include the two inflation factors and a uniform additive truncation bound.
 return F(total,Q)*F('1.00005')+F('1e-24')
limits=[
 dict(zip([530,540,550,560,600,700,800,900,1000,1500,2000,3000,4000,5000,6000,8000,10000],'.495 .414 .346 .289 .140 .0238 .00572 .00261 .001717 .000265 .000028 1.79e-7 8.53e-10 4.06e-12 2.29e-14 1.61e-18 3e-22'.split())),
 dict(zip([500,510,520,530,540,550,600,700,800,1000,1500,2000,3000,4000,5000,6000,8000],'.178 .145 .118 .096 .078 .064 .0235 .00478 .00230 .00120 .000182 .0000184 1.09e-7 4.94e-10 2.30e-12 1.29e-14 9.01e-19'.split()))]
def data():
 ans={}
 for mode,cut in [(0,204),(1,204),(1,179),(0,179)]:
  d={}
  for t,c in limits[mode].items():
   b=row(t,mode,cut)
   d[t]=[ceil(10**30*b),c,b<F(c)]
   if cut==204:need(b<F(c))
  ans['R'+('5'if mode else '2')+'-'+str(cut)]=d
 return ans
if __name__=='__main__':print(json.dumps(data(),sort_keys=True,indent=1))

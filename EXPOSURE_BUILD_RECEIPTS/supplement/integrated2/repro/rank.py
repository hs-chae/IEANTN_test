"""Independent interval evaluation of R in d8230dc7. Follow the manuscript rank condition. No new submissions."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from math import factorial
from functools import lru_cache
Q=10**66
def lower(v):
 return F(v.numerator*Q//v.denominator,Q)
def upper(v):return -lower(-v)
@lru_cache(maxsize=None)
def exponential(x,up):
 # bracket e^x for |x|<=4096, by positive series and reciprocation.
 r=abs(x)/4096;need(r<=1,'range')
 s=F(1);term=F(1)
 for j in range(1,54):
  term*=r/j;s+=term
 hi=s+2*term/54
 w=(hi if up else s)if x>=0 else (1/s if up else 1/hi)
 op=upper if up else lower
 w=op(w)
 for _ in range(12):w=op(w*w)
 return w
def endpoint(b,up):
 A=F('.20133');r=F('2.15');l=F('28.72963340459665')
 table=[(325,1),(432,2),(497,3),(542,4),(574,5),(599,6),(618,7),(658,10),(714,20),(750,50)]
 def wt(x,g=0,direction=up):
  h=max(g,A/(x-r))
  t=max(F(b),6/h)
  return 2*t**6*exponential(-x-t*h,direction)
 def slab(x,y,limit=None,d0=None):
  j=F('5.08')*y
  h=F(3,4)/y
  need(h>=A/(x-r)and b>j,'strip')
  total=wt(x,h)*F('.909')*j*exponential(1+F('5.08')*F('.75'),up)*b/(b-j)
  pivot=d0 is not None and d0*y<=F('.75')
  for i in range(1,51):
   row=[(a,n)for a,n in table if i+(1 if pivot else 0)>n]
   d=0
   if row:
    a,n=row[-1];d=F(a,1000)/y
    if pivot:d=min(h,((n+1)*d-d0)/n)
   z=wt(x,d);total+=min(limit,z) if limit else z
  return total
 def path(nodes,limit=None,d0=None):
  return sum(slab(F(x),F(y),limit,d0)for x,y in zip(nodes,nodes[1:]))
 def grid(v,n):return F(-(-v.numerator*10**n//v.denominator),10**n)
 # Round case thresholds upwards to 42 decimal places. Refine independently of the submitted decimal library.
 z0=grid(wt(l,0,True),42)
 f0=F('.8')*z0;f1=F('.999')*z0
 u=path([l]+([34,39,44,49,54,60,80,100,210]if b<=1460 else [38,46,54,60,80,100,210]),f0)
 for low,top,inc in [(f0,f1,F('.00021')),(f1,z0,F('.000001'))]:
  d=grid(A/(l-r)+inc,8)
  need(wt(l,d,True)<low,'cut')
  v=next(F(i,2)for i in range(58,100)if wt(F(i,2),0,True)<=low)
  nodes=[l,v]
  while nodes[-1]<58:nodes.append(nodes[-1]+1)
  nodes += [75,100,210]
  u=max(u,top+path(nodes,d0=d))
 return F('1.000000002')*u+F('1e-11')
def evaluate():
 res={}
 for b,w in [(1100,'285.091'),(1460,'101.714435'),(3400,'.0067319085')]:
  low=endpoint(b,False);high=endpoint(b,True)
  need(low<=high and (low>F(w)if b==1460 else high<F(w)),'comparison')
  res[str(b)]=[str((v*10**15).__floor__())+'e-15'for v in [low,high+F('1e-15')]]
 L=30;s=F('.92');a=F('.270');u=F(10)
 def ch(v,up):return (exponential(v,up)+exponential(-v,up))/2
 delta=exponential((s-a)*u/L,False)-ch((F(1,2)-a/L)*u,True)/ch((F(1,2)-s/L)*u,False)
 allowance=2*(s-a)*u/L*exponential(-(1-(a+s)/L)*u,True)
 need(delta>F('.00003660') and allowance<F('.00002926'),'ratio')
 return res
if __name__=='__main__':print(json.dumps(evaluate(),indent=1))

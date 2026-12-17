"""Verify every required start of the post-222 bridge by independent exact local valuations."""
from pathlib import Path
from collections import defaultdict
import math,json,sys
from fractions import Fraction as F
def need(x,s):
 if not x:raise ValueError(s)
N=2**20
P=[];mask=bytearray(N+1)
for p in range(2,N+1):
 if mask[p]:continue
 P.append(p)
 for i in range(2*p,N+1,p):mask[i]=1
def fac(m):
 need(m>0,'factor')
 out={}
 for p in P:
  if m==1:break
  if m<p*p:
   out[m]=1;m=1;break
  while m%p==0:out[p]=out.get(p,0)+1;m//=p
 need(m==1,'limit')
 return out
def sigma(p,e):return (p**(e+1)-1)//(p-1)
def exact(n,a,b,stop):
 need(0<a<b,'positive')
 u=fac(a);v=fac(b);r=F(1)
 for p in set(u)|set(v):
  y=1;l=0
  while y*p<=n:y*=p;l+=1
  i=l+u.get(p,0)-v.get(p,0)
  need(i>=0 and (p*y>=stop or l==0 and stop<=8353 and p>=stop),'integral')
  r*=F(sigma(p,i),sigma(p,l))
 return n*(r-1)
def verify(d,path):
 rows=[json.loads(t)for t in Path(path).read_bytes().splitlines()]
 W=[F(a)for a,b in next(r for r in rows if r['n']==361)['top']]
 need(len(W)==46 and F(1,4)>max(W),'thresholds')
 starts={p for p in P if 223<=p<=20000}
 for p in P:
  t=p*p
  while t<=N:
   if t>=223:starts.add(t)
   t*=p
 ends=dict(zip(sorted(starts),sorted(starts)[1:]+[N+1]))
 cert={};pools=defaultdict(dict)
 for line in Path(d).read_text().splitlines():
  k,base,x,y=line.split();n,x,y=map(int,(base,x,y))
  if n<223:continue
  need(n in ends,'start')
  if k=='B':
   # x is deleted product. y inserted product. Validate 100 distinct fillers at once.
   need(x>100*y and max(fac(y))<=n and max(fac(x))<=n,'B')
   # compute exact ratio at y/x then use H monotonicity
   s=1+exact(n,y,x,ends[n])/n
   need(n*(s*(F(x,y)-100)-1)>F(1,4),'gain')
   cert[n]='block'
  else:
   need(k=='P' and n<8353,'explicit')
   pools[n][F(x,y)]=exact(n,x,y,n+1)
 for n,pool in pools.items():
  vals=sorted(pool.values(),reverse=True)
  need(len(vals)>=46 and all(x>y for x,y in zip(vals,W)),'dominance')
  cert[n]='explicit'
 need(set(cert)==starts-{361},'missing')
 need(all(cert[n]=='block' for n in starts if n>=8353),'tail join')
 print('Verified',len(starts),'starts including the exact bottleneck at 361.',len(pools),'explicit sets,',len(cert)-len(pools),'multiplier blocks.')
if __name__=='__main__':verify(*sys.argv[1:])

from L import *
from decimal import Decimal as D,getcontext
import subprocess,sys
from functools import lru_cache
getcontext().prec=40
K=10**11
@lru_cache(None)
def log(p):return D(p).ln()
def row(n):
 l=D("1.055")/log(n)
 vals=[]
 def items(p):
  y=p
  while True:
   assert y<10**500
   h=log(p*y-1)-log(p)-log(y-1)
   yield n*h-l*log(p),p,y,log(p),h+log(p)
   y*=p
 b=D(0)
 base=[]
 for p in P:
  if p>n:break
  for v,_,y,m,s in items(p):
   if (v>0)!=(y<=n):
    base.append((p,y,1 if v>0 else -1))
    b+=abs(v)
   if y>n and v<=0:break
 B=int(b*K)+3
 for p in P:
  if p>n and (l*log(p)-n/D(p))*K>B+10:break
  cum=0
  for v,_,y,m,s in items(p):
   k=-1 if v>0 else 1
   c=max(0,int(abs(v)*K)-2)
   if k==1:
    cum+=c
    if cum>B:break
   if c<=B:vals.append((c,int(k*m*K),int(k*s*K),p,y,k))
 else:raise ValueError(n)
 vals.sort()
 M=S=0
 for p,y,k in base:
  M+=int(k*log(p)*K)
  S+=int(k*(log(p*y-1)-log(y-1))*K)
 assert (len(vals)+len(base))<10000
 assert sum(abs(m)+abs(s) for _,m,s,*w in vals)+abs(M)+abs(S)<10**18
 inp=f'{len(vals)} {B} {M-30000} {S+30000}\n'+''.join(f'{c} {m} {s}\n' for c,m,s,*w in vals)
 o=subprocess.run('./dfs',input=inp,capture_output=True,text=True,check=True)
 assert o.stdout.endswith('X\n')
 good={}
 for line in o.stdout.splitlines()[:-1]:
  a={}; A=F(1)
  for p,y,k in base+[vals[int(i)][3:] for i in line.split()]:
   a[p]=a.get(p,0)+k
   A*=F(p)**k
  if A>=1 or A in good:continue
  R=F(1)
  for p,k in a.items():
   y=p
   while y<=n:y*=p
   z=y*F(p)**k
   if z<p:break
   R*=(z-1)/(y-1)
  else:
   if R>=1:good[A]=n*(R-1)
 print(n,len(vals),o.stderr.strip(),len(good),*sorted([(c,A) for A,c in good.items()],reverse=True)[:3],flush=True)
 return good
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):row(n)

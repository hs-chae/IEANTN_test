"""Independent validator of scaled divisor-sum gains. Does not import the submitted code."""
from pathlib import Path
import ast,hashlib,math
from collections import Counter
from functools import lru_cache
def need(v,s):
 if not v:raise ValueError(s)
def sha(b):return hashlib.sha256(b).hexdigest()
@lru_cache(None)
def prime(p):
 need(2<=p<=24000**2,'prime domain')
 need(all(p%d for d in range(2,math.isqrt(p)+1)),'composite')
def component(n,hi,p,delta):
 prime(p)
 a=0;power=1
 while power*p<=n:
  power*=p;a+=1
 need(power*p>hi and a+delta>=0,'power change')
 return pow(p,a+delta+1)-1,p*power-1
def examine(data,reference):
 need(data.endswith(b'\n'),'partial last row')
 cutoffs=[173,243,512,1000,10000,20000,100000,1000000,10000000]
 target=[1,2,5,10,20,50,64];expected=173;block=[];seen=set();nslots=0
 for line in data.splitlines():
  need(len(line)<1000000 and all(x in b'()[]0123456789, ' for x in line),'alphabet')
  n,e,items=ast.literal_eval(line.decode())
  need(type(n)==type(e)==int and expected==n<=e<530334841 and type(items)is list,'coverage')
  expected=e+1;values={}
  for u,w in items:
   need(type(u)==type(w)==list and all(type(p)is int for p in u+w),'factor list')
   a,b=math.prod(w),math.prod(u)
   need(0<a<b and math.gcd(a,b)==1,'reduced multiplier')
   d=f=1
   for factors,sign in ((u,-1),(w,1)):
    for p,m in Counter(factors).items():
     x,y=component(n,e,p,sign*m);d*=x;f*=y
   need(d>f,'gain')
   v,r=divmod(1000000*n*(d-f),f)
   values[a,b]=v-int(r==0)
  nslots+=len(values)
  if n>=12823561:need(len(values)>=64,'multiplicity on continuation')
  block.append((n,sorted(values.values(),reverse=True)));seen.add(n)
 need(expected==530334841 and len(block)==2622 and block[540][0]==12823561,'handoff')
 q=next(v for n,v in block if n==994009)
 need(next(n for n,v in block if n>994009)==1018081 and q[0]>=12460705 and q[49]>=8480835,'million crossing')
 lines=[];result={}
 for k in target:
  first=next(n for n,v in block if len(v)>=k)
  values=[];res=[]
  for b in cutoffs:
   if b<1000 and (b not in seen or b<first):continue
   lo=max(first,b)
   q,n=min((v[k-1]if len(v)>=k else -1,n)for n,v in block if n>=lo)
   values.append((b,q));res.append([b,next(n for n,v in block if n>=lo),q,n])
  lines.append(str(k)+' '+str(values));result[k]=res
 text='\n'.join(lines)+'\n530334841\n'
 need(text==reference,'checked table')
 return dict(crossing=[q0 for n,v in block if n==994009 for q0 in (v[0],v[49])],blocks=len(block),coverage=[173,expected-1],streamSHA256=sha(data),tableSHA256=sha(text.encode()),rank_minima=result,distinct_per_block_total=nslots)

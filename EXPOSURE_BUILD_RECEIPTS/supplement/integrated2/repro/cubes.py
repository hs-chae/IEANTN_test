"""Additional post-lock check of all strict suffix records in 27a67b2b."""
from pathlib import Path
import sys,math,bisect,functools
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from extremes import logcert
def floorroot(n):
 a=1<<((n.bit_length()+2)//3)
 while True:
  b=(2*a+n//(a*a))//3
  if b>=a:return a
  a=b
@functools.lru_cache(None)
def logunit(d):return logcert(d,71)
def units(z,d,m):
 # Enclose 10^45 times m log(z/d) / (z/d)^2.
 a,b=logcert(z,71);c,e=logunit(d)
 return (a-e)*d*d*m*10**45/z**2,(b-c)*d*d*m*10**45/z**2
def check():
 orig=load(study/'masked.json.gz')
 rows=orig['objects'][orig['dirs']['27a67b2b'][3]['cube.out']].splitlines()
 N=409**3
 # odd-only sieve and bisection of the rank at the left end
 b=bytearray(b'\1')*((N+1)//2);b[0]=0
 for k in range(3,math.isqrt(N)+1,2):
  if b[k//2]:
   s=k*k//2;b[s::k]=bytes((len(b)-1-s)//k+1)
 ps=[2]+[2*j+1 for j,u in enumerate(b) if u]
 need(ps[-1]<N and len(ps)>4000000,'domain')
 cutoff=986*10**42;best=cutoff
 ends=units(408,1,len(ps)-bisect.bisect_right(ps,408**3))[0]
 need(ends>cutoff,'terminal')
 hits=0;records=[];j=409*128;checked=0;ambiguous=0
 for i in range(len(ps)-1,0,-1):
  q=ps[i]
  if q<27:break
  checked+=1
  # An interval of width 2^-19 containing q^(1/3) - 1, then direct binary searches.
  d=1<<19;u=floorroot(q<<57)-d
  lo=bisect.bisect_right(ps,u**3>>57);hi=bisect.bisect_right(ps,(u+1)**3>>57)
  while lo<hi:
   ambiguous+=1
   p=ps[lo]
   # sign of q - (p^(1/3)+1)^3
   if q-p-1>0 and (q-p-1)**3>27*p*q:lo+=1
   else:break
  m=i-lo
  if (j-1)**3>=q<<21 or j==409*128:
   j=(u>>12)+129
   z=j-128
   # t is below z/128. Rounding a lower bound for its decreasing factor down is safe.
   factor=math.floor(units(z,128,1)[0])
  if factor*m>cutoff:continue
  d=1<<249;u=floorroot(q*d**3)-d
  L=units(u+1,d,m)[0];H=units(u,d,m)[1]
  if L>cutoff:continue
  need(H<cutoff and math.floor(L)==math.floor(H),'precision')
  hits+=1
  value=math.floor(L)
  need(value!=best,'ties')
  if value<best:
   records.append((q,m,value));best=value
 need(int(rows[0])==hits and [tuple(map(int,x.split()))for x in rows[1:]]==records,'all records')
 need(records[0][:2]==(3545903,4507) and [r for r in records if r[0]>=101**3][-1][:2]==(3527759,4466),'claims')
 return dict(checked=checked,ambiguous=ambiguous,below=hits,suffix=len(records),last=list(records[0][:2]),from100=list([r for r in records if r[0]>=101**3][-1]))
if __name__=='__main__':
 z=check()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1))
 else:need(len(sys.argv)==1 and z==load(base/'math/cubes.json'),'receipt');print('Strict cube finite cutoffs verified')

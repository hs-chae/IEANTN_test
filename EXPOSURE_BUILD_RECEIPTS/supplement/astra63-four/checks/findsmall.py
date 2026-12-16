"""Optional generator for additional candidate ratios. Its choices carry no proof burden."""
from itertools import combinations
from bisect import bisect_left
from fractions import Fraction as F
from math import prod,isqrt
import sys,pathlib
sys.path.insert(0,str(pathlib.Path(__file__).resolve().parent))
from checksmall import factor,info,score
def probe(n):
 primes=[x for x in range(2,n+1) if list(factor(x))==[(x,x)]]
 Q=[p for p in primes if p>n//2][-(62 if n in [289,343,361,367,373,379,383,389,397,409,431] else 44):]
 ds=sorted((prod(v),prod(p+1 for p in v))for i in [1,2,3,4]for v in combinations(Q,i))
 lo=ds[0][0];hi=ds[-1][0]
 A=[]
 for p in primes:
  if p>3*isqrt(n):break
  w=p
  while p*w<=n:w*=p
  t=p*(w*p-1)//(p-1)
  A.append((p,t))
 A.sort(key=lambda z:z[1]*z[0].bit_length())
 A=A[:18]
 X=[i for i in range(n+1,14*n//10+1)if list(factor(i))==[(i,i)]]
 pool={}
 def trial(i,a,b,c,ex):
  if a>=hi:return
  if ex and a>=lo-4:
   j=bisect_left(ds,(a+1,))
   for d,h in ds[j:j+8]:
    if a*b>h*c:pool[F(a,d)]=F(n*(a*b-c*h),c*h)
  if n<465 and i<=len(A):
   for j,p in enumerate(X):
    if a*p>=hi:break
    trial(len(A)+1,a*p,b*(p+1),c*p,True)
    for l in X[:j]:
     if a*p*l>=hi:break
     trial(len(A)+1,a*p*l,b*(p+1)*(l+1),c*p*l,True)
  for j in range(i,len(A)):
   p,t=A[j]
   aa,bb,cc=a,b,c
   while aa*p<hi and t<13*n:
    aa*=p;bb*=t+1;cc*=t
    trial(j+1,aa,bb,cc,True)
    t=p*t+p
 trial(0,1,1,1,False)
 return sorted(pool,key=lambda k:-pool[k])[:15]
if __name__=='__main__':
 import sys
 for x in sys.argv[1:]:
  u=probe(int(x))
  print(x,len(u),[round(float(score(int(x),*info(w))),4)for w in u[:10]],file=sys.stderr,flush=True)
  for w in u:print(w,flush=True)


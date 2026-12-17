"""No numerical logarithms, no floating sorting, no imported discovery code."""
import ast,itertools,math,sys
from fractions import Fraction as F
from collections import defaultdict
def check(c,m):
 if not c:raise ValueError(m)
H=2**20
def sieve(n):
 s=bytearray(n+1)
 for p in range(2,n+1):
  if not s[p]:
   yield p
   for j in range(p+p,n+1,p):s[j]=1
primes=set(sieve(H))
def factor(x):
 res={}
 p=2
 while p*p<=x:
  if x%p==0:
   b=1
   while x%p==0:x//=p;b*=p
   res[p]=b
  p+=1
 if x>1:res[x]=x
 return res
def nextpow(p,n):
 t=p
 while t<=n:t*=p
 return t
events=set()
for p in primes:
 t=p
 while t<H:
  if 197<=t<729 or t>=729 and t>p:events.add(t)
  t*=p
ends={a:b for a,b in zip(sorted(events),sorted(events)[1:]+[H])}
def verify(stream):
 ok=defaultdict(set);nrow=0
 for line in stream:
  n,h,Q,P,y=line.strip().split('|')
  n,h,y=int(n),int(h),int(y)
  check(n in ends,'base')
  Q=ast.literal_eval(Q);P=ast.literal_eval(P)
  check(len(set(Q))==len(Q)>0 and all(q in primes and q<=n<q*q for q in Q),'removed')
  M=math.prod(Q)
  check(0<y<M,'range')
  f=factor(y)if n<729 else factor(P)
  check(not set(Q)&set(f) and all(p in primes or p>H and all(p%q for q in primes if q*q<=p) for p in f),'prime')
  check(y%math.prod(f.values())==0,'division')
  ratio=F(y,math.prod(q+1 for q in Q))
  for p,b in f.items():
   t=nextpow(p,n)
   check(t>=ends[n],'stable')
   ratio*=F(b*t-1,b*(t-1))
  check((ratio-1)*n>F(17,100),'gain')
  ok[n].add(F(y,M));nrow+=1
 miss=[(n,ends[n]) for n in sorted(events) if len(ok[n])<3]
 print(len(events),'required blocks,',nrow,'validated rows, uncovered intervals',miss)
 if 512 in ok:print('extra fractions',sorted(map(str,ok[512])))
 check(miss==([] if sys.argv[1:]==['--extra']else [(512,521)]),'coverage')
if __name__=='__main__':verify(sys.stdin)

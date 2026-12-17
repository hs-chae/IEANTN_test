from L import *
from bisect import bisect_left
def near(n):
 Q,b=prep(n)
 best=F(0);W=None
 for h in range(1,5):
  ds=sorted((prod(q),prod(p+1 for p in q),q) for q in combinations(Q[-(20 if h<=3 else 14):],h))
  if not ds:continue
  for k in range(1,11):
   for combo in combinations(b[:12],k):
    a=[p for f,p in combo];A=prod(a)
    j=bisect_left(ds,(A+1,))
    for D,C,q in ds[j:j+2]:
     if not set(a).isdisjoint(q):continue
     c=n*(prod(f for f,p in combo)*A/C-1)
     if c>best:best=c;W=a,q
     if c>F(1,50):return best,W
 return best,W
for n in sorted(J.union(P)):
 if n<50:continue
 if n>6961:break
 if run(n)<len(T)-1:continue
 c,w=near(n)
 if n>389:assert c>F(1,50)
 print(n,float(c),w)

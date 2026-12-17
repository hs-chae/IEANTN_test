from L import *
from bisect import bisect_right as br
def hunt(n,width=14,want=5):
 Q,b=prep(n); Q=Q[-width:]
 i=br(P,n)
 new=P[i:i+width]
 sets=[(1,1)]
 for f,p in b[:14]:
  if p not in Q:sets.extend([(A*p,S*float(f)) for A,S in sets])
 for p,k in [(2,4),(3,2),(5,1)]:
  y=p
  while y<=n:y*=p
  y*=p
  sets.extend([(A*p**j,S*(y*p**j-1)/((y-1)*p**j)) for A,S in sets if A%p==0 for j in range(1,k+1)])
 sets.sort(key=lambda z:n*(z[1]-1)-0.9*__import__('math').log(z[0])/__import__('math').log(n),reverse=True)
 ds={}
 for h in range(1,10):
  for q in combinations(Q,h):
   D=prod(q);ds[D]=prod(p+1 for p in q)
 keys=sorted(ds)
 good={}
 for h in range(2):
  for a,s in sets[:4000]:
   for r in combinations(new,h):
    A=a*prod(r);j=br(keys,A)
    for D in keys[j:j+1]:
     gain=n*(A*s*prod(1+1/p for p in r)/ds[D]-1)
     if gain>0:good[(A,D)]=gain
   if len(good)>want and sorted(good.values())[-want]>.26:break
  if len(good)>=want and sorted(good.values())[-want]>.26:break
 return sorted([(c,*k) for k,c in good.items()],reverse=True)[:want]

def verify(n,a,d):
 assert a<d
 R=F(1)
 for p in P:
  if a==d==1:break
  y=p
  while y<=n:y*=p
  z=F(y)
  while a%p==0:z*=p;a//=p
  while d%p==0:z/=p;d//=p
  assert z>=p
  R*=(z-1)/(y-1)
 assert a==d==1
 return n*(R-1)
from exact import row
W=sorted(row(361).values(),reverse=True)
assert len(W)==46 and 0<W[-1]<=W[0]<F(1,4)

for line in list(open("fails"))[1:]:
 n=int(line.split()[0])
 if n==256:c=sorted(row(n).values(),reverse=True)
 else:
  o=hunt(n,14,46)
  c=sorted({F(a,d):verify(n,a,d) for _,a,d in o}.values(),reverse=True)
 if len(c)<46 or not all(x>y for x,y in zip(c,W)):print(n,len(c))

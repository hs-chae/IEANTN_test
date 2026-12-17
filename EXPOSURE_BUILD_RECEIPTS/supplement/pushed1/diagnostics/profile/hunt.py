from L import *
from bisect import bisect_right as br
def hunt(n,width=14,want=5):
 Q,b=prep(n); Q=Q[-width:]
 i=br(P,n)
 new=P[i:i+width]
 sets=[(1,1)]
 for f,p in b[:10]:
  if p not in Q:sets.extend([(A*p,S*float(f)) for A,S in sets])
 for p,k in [(2,4),(3,2),(5,1)]:
  y=p
  while y<=n:y*=p
  y*=p
  sets.extend([(A*p**j,S*(y*p**j-1)/((y-1)*p**j)) for A,S in sets if A%p==0 for j in range(1,k+1)])
 sets.sort(key=lambda z:n*(z[1]-1)-0.9*__import__('math').log(z[0])/__import__('math').log(n),reverse=True)
 ds={}
 for h in range(1,6):
  for q in combinations(Q,h):
   D=prod(q);ds[D]=prod(p+1 for p in q)
 keys=sorted(ds)
 good={}
 for h in range(4):
  for a,s in sets[:max(100,2000//(h+1)**2)]:
   for r in combinations(new,h):
    A=a*prod(r);j=br(keys,A)
    for D in keys[j:j+1]:
     gain=n*(A*s*prod(1+1/p for p in r)/ds[D]-1)
     if gain>0:good[(A,D)]=gain
   if len(good)>want and sorted(good.values())[-want]>.26:break
  if len(good)>=want and sorted(good.values())[-want]>.26:break
 return sorted([(c,*k) for k,c in good.items()],reverse=True)[:want]
if __name__=='__main__':
 for n in sorted(J.union(P)):
  if n<223 or n>8352:continue
  if n>600 and n not in J:continue
  if run(n)<=2:continue
  o=hunt(n)
  print(n,len(o),*(round(c,4) for c,a,d in o),flush=True)

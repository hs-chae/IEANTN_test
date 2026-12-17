from hunt import *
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
for n in sorted(J.union(P)):
 if n<223 or n>=8353 or n==361:continue
 if run(n)<=2:continue
 for width in [14,20]:
  o=hunt(n,width,46)
  c=sorted({F(a,d):verify(n,a,d) for _,a,d in o}.values(),reverse=True)
  if len(c)==46 and all(x>y for x,y in zip(c,W)):break
 else:print(n,len(c),flush=True)

"""Integer-only challenger for small sharp multiplicative gains. No floating logarithms, no data from any search."""
import sys,math,json,itertools
from fractions import Fraction
def require(x):
 if not x:raise ValueError('exclusion check')
H=1400
P=[p for p in range(2,H+1) if all(p%q for q in range(2,math.isqrt(p)+1))]
def ceil(x,y):return (x+y-1)//y
S=2**64
def search(n):
 D=max(1,(n*(n.bit_length()*69-35))//100)
 # tuning by the integer binary scale, no transcendental estimate is needed
 if n>=128:D=n*(470+(n-128)*5//8)//100
 if n>193:D=n*(559 if n>=330 else 501)//100
 L=V=1
 cap=S
 opts=[]
 for p in P:
  q=f=1
  while q*p<=n:q*=p;f=f*p+1
  L*=q;V*=f
  ls=[];x=y=1
  while True:
   num,den=y*q,x*f
   g=math.gcd(num,den)
   a=ceil(S*q*(num//g)**D,x*(den//g)**D)
   ls.append((a,x,y))
   if x>q and a<S//(2**24):
    require((y*p+1)**D<y**D*p**(D+1))
    break
   x*=p;y=p*y+1
  m=max(ls)[0]
  require(m>=S)
  cap=ceil(cap*m,S)
  opts.append((m,ls))
 require(cap<S*2**24)
 require(cap*(H+1)**D<S*H**(D+1))
 fixed=sigma=1
 active=[]
 for b,ls in opts:
  choices=sorted([(a,x,y) for a,x,y in ls if a*cap>b*S],reverse=True)
  if not choices:return (L,V,[],0)
  if len(choices)==1:
   fixed*=choices[0][1];sigma*=choices[0][2]
  else:active.append((b,choices))
 active.sort(key=lambda t:Fraction(t[1][1][0],t[0]))
 found=[];nodes=0
 def dfs(i,x,y,u):
  nonlocal nodes
  nodes+=1
  if x>=L:return
  if i==len(active):
   if y>=V:found.append((y,x))
   return
  b,table=active[i]
  for a,q,f in table:
   h=ceil(a*u,b)
   if h<=S:break
   dfs(i+1,x*q,y*f,h)
 dfs(0,fixed,sigma,cap)
 return L,V,sorted(found,reverse=True),nodes
def main(ns):
 for n in ns:
  L,V,best,nodes=search(n)
  print(json.dumps(dict(n=n,count=len(best),ties=sum(y==V for y,x in best),top=[(str(Fraction(n*(y-V),V)),str(Fraction(x,L)))for y,x in best[:10000]],nodes=nodes)),flush=True)
if __name__=='__main__':
 ns=list(map(int,sys.argv[1:]))
 main(ns or sorted({p**a for p in P for a in range(1,8)if p**a<=193}))

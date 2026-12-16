"""Integer interval refinement, suffix minima and the distribution of included starts."""
from fractions import Fraction as F
from functools import lru_cache
import json,sys,hashlib,math
from pathlib import Path
def need(b):
 if not b:raise ArithmeticError('unresolved comparison')
D=10**80;T=10**48
s=sum(F(1,math.factorial(j)) for j in range(81))
E=int(s*D)
need(s*D>=E and (s+F(2,math.factorial(81)))*D<E+1)
need(12242053029736146*D<=E*2**52<(E+1)*2**52<12242053029736147*D)
def series(n,d):
 need(0<=n and 3*n<=d)
 z=D*n//d;u=z;out=0
 for i in range(1,172,2):
  out+=2*(u//i);u=u*z//D;u=u*z//D
 return out
L=series(1,3)
need(2*D*9<173*8*3**173 and 40*(1+2*86*5)<50000)
need(3121657384082679*D<=L*2**52<(L+50000)*2**52<3121657384082680*D)
need(2*2**52*9<37*8*3**37)
@lru_cache(240000)
def ln(n):
 k=n.bit_length()-1
 need(0<=k<40)
 return k*L+series(n-2**k,n+2**k)
def val(a,b,n,jump=False):
 x,y=(E*n,(E+1)*n) if jump else (D*n,D*n)
 l=ln(n)+(D if jump else 0);u=l+50000
 # Return a rigorous closed interval in units 1/T.
 return ((T*E*b*l**5)//(D**5*y)-(T*a*a*u**6)//(D**4*x*x)-1,
         (T*(E+1)*b*u**5)//(D**5*x)-(T*a*a*l**6)//(D**4*y*y)+1)
def less(x,y):return x[1]<y[0]
def bound(x,places=32):
 k=10**(48-places)
 b=x[0]//k;u=-((-x[1])//k)
 def out(v):
  a=abs(v);return ('-' if v<0 else '')+str(a//10**places)+'.'+str(a%10**places).zfill(places)
 return [out(b),out(u)]
def small(v):
 def pi(n):return sum(all(p%d for d in range(2,math.isqrt(p)+1))for p in range(2,n+1))
 for n in range(1,150):
  a=pi(n);b=pi(n*D//(E+1))
  left=T*E*b*ln(n)**5//(D**6*(n+1))
  right=T*a*a*(ln(n+1)+50000)**6//(D**6*n*n)
  need(left-right-1>v[1])
def pairmax(A,B):return max(A[0],B[0]),max(A[1],B[1])
def pairmin(A,B):return min(A[0],B[0]),min(A[1],B[1])
def main(f):
 s0=f.read_bytes()
 zero=(0,0);one=(T,T)
 rows=[];cap=one;last=331318235739
 tot={c:[0,0,0]for c in [0,1,2,3,4,5,6,7,8,9,10]}
 cuts=[0,100,250,500,600,700,780,800,803,900,999,1000]
 thresholds={};top=[];global_max=[];checks=0;js=0
 for line in s0.decode().splitlines():
  p,a,b,n,*r=map(int,line.split());need(150<=p<n<=331318235738 and n<=last)
  last=p
  need(r==sorted(set(r)))
  keep=[]
  for j in r:
   if (E+1)*j<p*D:b+=1
   elif E*j>n*D:pass
   else:
    need(p*D<E*j<(E+1)*j<n*D)
    keep.append(j)
  v=val(a,b,p);checks+=1
  if less(cap,v):continue
  need(less(v,cap))
  rows.append([p,a,b,n,*keep])
  target={i:(i*T//1000,)*2 for i in cuts if less(v,(i*T//1000,)*2)and (less((i*T//1000,)*2,cap)or (i==1000 and cap==one))}
  for i in target:thresholds[i]=[p,'open',a,b]
  for j in keep:
   left=val(a,b,j,True);b+=1;right=val(a,b,j,True)
   if less(cap,left):continue
   need(less(left,cap)and less(left,right))
   for i,t in target.items():
    need(less(t,left)or less(right,t)or less(left,t)and less(t,right))
    if less(left,t)and less(t,right):thresholds[i]=[p,'included',j]
    if less(right,t):thresholds[i]=[p,'open',a,b]
   end=pairmin(cap,right)
   if less(zero,end):
    begin=pairmax(zero,left)
    need(less(begin,end))
    global_max.append([end[0]-begin[1],end[1]-begin[0],j])
   for c in range(11):
    x=left if c==0 else pairmax(zero,left)
    y=end if c==0 else pairmin(end,(c*T//10,)*2)
    if x[0]>=y[1]:continue
    need(less(x,y));t=tot[c];t[0]+=1;t[1]+=y[0]-x[1];t[2]+=y[1]-x[0]
   js+=1
  need(less(cap,val(a,b,n)))
  cap=v
 small(cap)
 need(set(thresholds)==set(cuts))
 m=max(global_max)
 need(all(x[1]<m[0]for x in global_max if x[2]!=m[2]))
 rows.reverse()
 text=''.join(' '.join(str(j)for j in r)+'\n'for r in rows)
 if len(sys.argv)==3:
  need(sys.argv[2]=='--table');sys.stdout.write(text);return
 mass={str(c):[v[0],*bound(v[1:])]for c,v in tot.items()}
 print(json.dumps(dict(rows=len(rows),candidates=checks,first=rows[0],minimum=bound(cap),last=rows[-1],mass=mass,jumps=js,largest=[m[2],*bound(m)],thresholds=thresholds,source=hashlib.sha256(s0).hexdigest(),table=hashlib.sha256(text.encode()).hexdigest()),indent=1,sort_keys=True))
if __name__=='__main__':main(Path(sys.argv[1]))

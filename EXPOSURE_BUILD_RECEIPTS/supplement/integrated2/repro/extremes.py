"""Independent interval enclosure for the six sharpness tests, with an alternative sieve of the critical blocks."""
from pathlib import Path
import json,sys,math,hashlib
from fractions import Fraction as F
def need(v,why):
 if not v:raise ValueError(why)
def ceiling(a,b):return (a+b-1)//b
def logcert(x,k):
 # natural log by reduction to atanh on [0,1/3]. The interval encloses the actual irrational.
 q=10**k
 def p(a,b):
  t=a*q//b;v=t;s=0
  for n in range(1,4*k+1,2):
   s+=v//n
   v=v*t//q*t//q
  need(2*q*9<8*(4*k+1)*3**(4*k+1),'tail')
  return s*2
 r=x.bit_length()-1;y=1<<r
 a=r*p(1,3)+p(x-y,x+y)
 return (F(a,q),F(a+(r+1)*(12*k+1),q))
def bases(x):
 q=x
 for p in range(2,math.isqrt(x)+1):
  if not x%p:
   while not q%p:q//=p
   return p if q==1 else 0
 return x
def block(X,m,d,k):
 a=ceiling(X,m);z=ceiling(X,d)
 t=[(i,p)for i in range(a,z) if (p:=bases(i))]
 pr=math.prod(p for _,p in t)
 return [a,z,len(t),sum(i==p for i,p in t),hashlib.sha256(pr.to_bytes((pr.bit_length()+7)//8,'big')).hexdigest(),*logcert(pr,k)]
def test(path,k=120):
 rows={};Q=2**40
 L,H=logcert(2,k)
 need(L>F('0.693') and H<F('0.694'),'log')
 for s in Path(path).read_text().splitlines():
  j,u,n,z,c,x,m,r0,v,y,b,r,w,a,e,t=map(int,s.split())
  d=j**3
  need(20<=j<=37 and u in (4,11)and m==d+u and r0==0 and n>0 and 0<c<n and 2**j*m<x<=2**(j+1)*m,'range')
  need((j,u)not in rows,'unique')
  cc=F(c*m*j*d,u*x)
  if j<=28:
   need(b==e==m and 0<r<=z and 0<t<=z and y!=a and (1<<j)*m<min(y,a)<=max(y,a)<=(2<<j)*m,'margins')
   dd=F(v*m*d,Q*u*y);ee=F(w*m*d,Q*u*a)
   du=F((v+8192*r)*m*d,Q*u*y)
   need(dd<du and dd<=ee,'ordering')
  else:
   need((v,y,b,r,w,a,e,t,z)==(0,1,0,0,0,1,0,0,0),'upper bands')
   dd=L*cc;du=None;ee=None
  rows[j,u]=dict(j=j,u=u,C=cc,D=dd,Cx=F(x,m),Dx=F(y,m),events=[n,z],jump=r,second=ee,du=du)
 need(len(rows)==36,'bands')
 sol={}
 for start in (20,22,24):
  for u in (4,11):
   d=start**3;m=d+u;row=rows[start,u]
   Dtail=1-F('0.053886')*(2+F(u,38**3))/(u*L**3)
   Ctail=Dtail*38/((38+1)*H+F(u,38**3))
   Cnext=min([Ctail]+[rows[j,u]['C'] for j in range(start+1,38)])
   Dnext=min([Dtail,row['second']]+[rows[j,u]['D'] for j in range(start+1,38)])
   for f in ['C','D']:
    X=row[f+'x']*m
    need(X.denominator==1,'event')
    X=int(X)
    lo,hi,num,c,sha,l,h=block(X,m,d,k)
    if f=='C':
     q=F(c*m*d*start,u*X)
     need(row[f]==q<Cnext,'sharp C')
     upper=q;lower=q;other=Cnext
    else:
     lower=l*F(m*d,u*X);upper=h*F(m*d,u*X)
     need(num==row['jump']and row[f]<=lower<upper<=row['du'] and upper<Dnext,'sharp D')
     other=Dnext
    sol[f'{start}-{f}{u}']=dict(position=str(F(X,m)),inf_lo=str(lower),inf_hi=str(upper),other=str(other),band_tail=str(Ctail if f=='C'else Dtail),power_count=num,prime_count=c,first=lo,end_excluded=hi,product_hash=sha,factor=str(F(m*d,u*X)),digits=k)
 return dict(axes=sol,bands=[{k:str(v)for k,v in r.items()}for r in rows.values()])
if __name__=='__main__':print(json.dumps(test(sys.argv[1],int(sys.argv[2])if len(sys.argv)==3 else 120),indent=1))

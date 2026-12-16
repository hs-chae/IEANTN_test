"""Verify each lower and upper obstruction by rational inequalities, including changing L_n."""
import json,sys,hashlib
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
from checksmall import info
def need(ok,msg):
 if not ok:raise ArithmeticError(msg)
def read(f):return json.loads(Path(f).read_bytes())
def score(w,l,h):
 u,v=info(w)
 top=bottom=1
 for a,b,adding in ((u,h,True),(v,l,False)):
  for p,s in a:
   m=1
   while m*p<=b:m*=p
   if not adding:need(m%s==0,'denominator')
   top*=p*(m*s if adding else m//s)-1
   bottom*=p*m-1
 return F(l*(top-bottom),bottom)
def ranked(l,h,Q):
 d=set(map(F,Q))
 need(len(d)==len(Q)and all(w>0 and w<1 for w in d),'distinct')
 return sorted((score(w,l,h)for w in d),reverse=True)
def offer(l,h,ranks):
 for n in range(l,h+1):
  for j,c in enumerate(ranks[:142]):bound[n][j]=max(c,bound[n][j])
base=Path(__file__).resolve().parents[1]
records=read(base/'checks'/'exhaust.json')
extra=[read('row-%d.json'%n)for n in (361,367,373,379,383,389,397)]
need(records[-1]['scores']==extra[0]['scores'],'361 check')
proof={v['n']:[F(a)for a,w in v['scores']]for v in records+extra}
bound=[[F(0)]*142 for n in range(8395)]
for n in [173,179,181,191,193,361,367,373,379,383,389,397]:
 end={173:178,179:180,181:190,191:192,193:196,361:366,367:372,373:378,379:382,383:388,389:396,397:400}[n]
 for y in range(n+1,end+1):
  for p in range(2,y+1):
   if any(p%d==0 for d in range(2,p)):continue
   z=p
   while z<y:z*=p
   need(z!=y,'new prime power')
 for y in range(n,end+1):offer(y,y,[x*F(y,n)for x in proof[n]])
for f in ['proposals.txt','added.txt']:
 for line in open(f):
  l,h,*Q=line.split();l=int(l);h=int(h)
  offer(l,h,ranked(l,h,Q))
for y in range(8226,8395):offer(y,y,[F(1,3)]*142)
offer(8394,8394,[F(1,2)]*10)
def predicted(n,r):
 if n<173:return None
 if n<=178:return proof[173][r-1]*F(n,173)if r<=2 else None
 if n<=180:return proof[181][r-1]if r<=3 else None
 if n<=190:return proof[181][r-1]*F(n,181)if r<=5 else None
 if n<=196:
  j=191 if n<193 else 193
  return min(proof[j][r-1]*F(n,j),proof[361][r-1])if r<=len(proof[j])else None
 if n<=378:
  j=361 if n<=366 else 367 if n<=372 else 373
  return proof[j][r-1]*max(F(1),F(n,j))if r<=len(proof[j])else None
 if r>10:raise ValueError
 return min(proof[j][r-1]*max(F(1),F(n,j)) for j,last in [(379,382),(383,388),(389,396)]if n<=last)
rows=[];R=[F(1,2)]*10+[F(1,3)]*132
third=[8394]*10
for n in range(8393,172,-1):
 R=list(map(min,bound[n],R))
 for i,x in enumerate(R[:10]):
  if x>F(1,3):third[i]=n
 if n>396:continue
 if n<=378:
  count,ob=min((len(T),a) for a,T in proof.items()if a>=n or a==max(j for j in proof if j<=n)and a in [173,179,181,191,193,361,367,373])
  need(count<=142 and predicted(n,count+1)is None,'coverage')
 else:count=10
 for j in range(count):
  high,anchor=min((T[j]*max(F(1),F(n,a)),a)for a,T in proof.items() if a>=n or a==max(j for j in proof if j<=n)and a not in [197,199])
  need(0<R[j]==high==predicted(n,j+1),(n,j+1,R[j],high))
  rows.append([n,j+1,str(high),anchor])
need(third==[379]+[389]*4+[397]*4+[400],'strict third')
need(not proof[172]and predicted(378,1)<=F(1,3)and len(rows)==9654,'completeness')
need(proof[361][0]<F(1,3) and proof[379][0]>F(1,3)and proof[383][0]>F(1,3),'one')
for n,j,end in [(383,2,388),(389,6,396),(397,10,399)]:
 need(proof[n][j-1]*F(end,n)<=F(1,3),'third cutoff')
if sys.argv[1:]==['--csv']:
 print('N,r,exclusive_coefficient,exhausted_index')
 for item in rows[::-1]:print(*item,sep=',')
 sys.exit(0)
if sys.argv[1:]:raise ValueError('supported option is --csv')
print(json.dumps(dict(total=len(rows),sha256=hashlib.sha256(json.dumps(rows).encode()).hexdigest(),earliest_at_one_third=third,counts={n:len(proof[n])for n in sorted(proof)}),indent=1))


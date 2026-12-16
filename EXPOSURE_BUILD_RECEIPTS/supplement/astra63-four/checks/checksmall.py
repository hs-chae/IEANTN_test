from fractions import Fraction as F
import json,sys
from math import prod,isqrt
def need(x):
 if not x:raise ArithmeticError
def factor(u):
 p=2
 while p*p<=u:
  v=1
  while u%p==0:
   u//=p;v*=p
  if v>1:yield p,v
  p+=1
 if u>1:yield u,u
def info(w):
 need(0<w<1)
 return list(factor(w.numerator)),list(factor(w.denominator))
def score(n,u,v):
 a=b=1
 for side,m in enumerate([u,v]):
  for p,s in m:
   t=1
   while p*t<=n:t*=p
   if side==1 and t%s:return -1
   a*=(t*s if not side else t//s)*p-1
   b*=p*t-1
 return F(n*(a-b),b)
def table():
 data={row['n']:[F(c)for c,v in row['scores']]for row in json.load(open('exhaust.json'))}
 need(set(data)=={172,173,179,181,191,193,197,199,361} and not data[172])
 D={F(line):info(F(line)) for line in open('seeds.txt')}
 points=set(range(173,199))
 for u,v in D.values():
  for p,_ in u:
   r=p
   while r<4000:
    if r>=173:points.add(r)
    r*=p
 best=[F(1,4)]*10
 results=[]
 for n in sorted(points,reverse=True):
  ranks=sorted((score(n,*uv) for uv in D.values()),reverse=True)[:10]
  need(len(ranks)==10)
  best=list(map(min,best,ranks))
  if n>198:continue
  a=max(k for k in data if k<=n)
  line=[]
  for i in range(min(10,len(data[a]))):
   ub,where=min([(F(n,a)*data[a][i],n)]+[(v[i],b)for b,v in data.items()if b>n])
   need(0<best[i]<=ub)
   line.append(dict(r=i+1,lower=str(best[i]),upper=str(ub),obstruction=where,sharp=best[i]==ub))
  results.append(dict(N=n,count=len(data[a]),rows=line))
 need(all(x['sharp']for row in results if row['N']<=193 for x in row['rows']))
 print(json.dumps(dict(rays=results[::-1],seeds=len(D),points=len(points)),indent=1))
if __name__=='__main__':table()

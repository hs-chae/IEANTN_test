"""Replay bounded witness sets and prove exact earliest starts and gain limits."""
import sys,json,hashlib,itertools,subprocess,os
from pathlib import Path
from fractions import Fraction as F
from concurrent.futures import ThreadPoolExecutor
def need(b,why):
 if not b:raise ValueError(why)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def mulread(f):
 d=json.loads(f.read_text());return [F(x)for x,w in d['scores']]
def same_lcm(a,b):
 for n in range(a+1,b+1):
  for p in range(2,n+1):
   if any(p%i==0 for i in range(2,p)):continue
   u=p
   while u<n:u*=p
   need(u!=n,'intervening power')
first=[(373,378),(379,382),(383,388),(389,396),(397,400),(401,408),(409,418),(419,420),(421,430)]
last=[(529,540),(541,546),(547,556),(557,562),(563,568),(569,570),(625,630)]
counts=[142,293,507,891,1633,2764,4957,9823,16992,6604,13808,28023,62482,135961,289537,241580]
starts=[(143,379),(294,383),(508,389),(892,397),(1634,401),(2765,409),(4958,419),(6605,541),(13809,547),(28024,557),(62483,563),(135962,569)]
def run():
 d=Path(sys.argv[1]).resolve(strict=True)
 trials=Path('trials.txt').read_text().splitlines()
 def test(row):
  q=row.split()
  need(len(q)==9 and all(x.replace('.','',1).isdigit() for x in q),'trial')
  z=subprocess.run([d/'join',*q],capture_output=True,text=True,check=True)
  a,b,c,n,s,t=map(int,z.stdout.split())
  need([a,b,c]==list(map(int,q[:3]))and n>0 and n<=s*t,'match')
  return a,b,c,n,s,t
 with ThreadPoolExecutor(int(os.getenv('JOBS','4')))as pool:
  lower=list(pool.map(test,trials))
 group={}
 for a,b,c,n,s,t in lower:group.setdefault((a,b),[]).append((c,n))
 anchors=first+last
 vals={};hashes={}
 for (a,b),count in zip(anchors,counts,strict=True):
  same_lcm(a,b)
  if a<=397:
   f=Path('../frontier/row-%d.json'%a);v=mulread(f)
  else:
   f=d/('out%d'%a)
   r=[s.split()for s in f.read_text().splitlines()]
   need(len(set(w for _,w in r))==len(r),'duplicate')
   v=sorted((F(t)for t,w in r),reverse=True)
  need(len(v)==count and min(v)>0,'exhausted count')
  hashes[a]=sha(f);vals[a]=v
 # For each rank, the first eligible n is one more than the end of the last obstructing plateau.
 C=[None]*241581
 csv=hashlib.sha256()
 data=[];reps={}
 for (r0,N),r1 in zip(starts,[r for r,n in starts[1:]]+[241581],strict=True):
  ob=next(a for a,b in anchors if b==N-1)
  need(len(vals[ob])<r0,'earlier start')
  for r in range(r0,r1):
   q,where=min((v[r-1],a)for a,v in vals.items()if a>=N)
   need(0<q<F(1,10),'coefficient')
   C[r]=q
   line=f'{r},{N},{q},{where}\n'
   csv.update(line.encode())
   if '--csv'in sys.argv:sys.stdout.write(line)
   if r in (r0,r1-1,100000,200000,150000):reps[r]=[N,str(q),where]
  data.append([r0,r1-1,N,str(max(C[r0:r1]))])
 # At rank r use just one complete list. Different lists may overlap.
 floors={}
 change=sorted(set(x for a,b in list(group)+anchors for x in (a,b+1)))
 need(change[0]==373 and change[-1]==12000,'range')
 for a in change[:-1]:
  act=[(l,h) for l,h in anchors if l<=a<=h]
  if act:continue
  items=[item for (l,h),g in group.items() if l<=a<=h for item in g]
  cap=6604 if a<529 else 241580
  key=cap,tuple(sorted((c,min(n,cap))for c,n in items))
  if key not in floors:
   start=143
   for c,n in sorted(key[1],reverse=True):
    if n<start:continue
    need(max(C[start:n+1])<=F(c,1000),('gap',a,c,n,start,max(C[start:n+1])))
    start=n+1
   need(start==cap+1,('multiplicity',a,start,cap))
   floors[key]=True
 if '--csv'not in sys.argv:
  print(json.dumps(dict(hashes=hashes,first=data,selected=reps,intervals=len(group),certificates=lower,rows=241580-142,body_sha=csv.hexdigest()),indent=1))
if __name__=='__main__':run()

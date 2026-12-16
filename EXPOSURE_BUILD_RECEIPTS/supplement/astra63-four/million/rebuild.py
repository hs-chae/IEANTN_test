"""Recover every rank endpoint. Only the explicitly listed inputs are read."""
import hashlib,os,sys,subprocess,math,json,re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from fractions import Fraction as F

def need(b):
 if not b:raise ArithmeticError('witness check failed')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
from math import isqrt
steps=[(741,600000),(676,700000),(581,800000),(494,931083),(391,1000000),(341,1150000),(241,1300000),(152,1400000),(98,1500000),(46,1593330)]
def needs(b):
 h=b.bit_length()-1
 g=F(693*h,1000)+F(2*(b-2**h),b+2**h)
 mult=max(F(1),F(isqrt(b*10**6)+1,27000)*F(661,100)/g)*F(742,739)
 return [(int(-(-c*mult//1)),k)for c,k in steps]
def plateau(a,b):
 for x in range(a+1,b+1):
  # A number is a prime power iff it has just one distinct prime divisor.
  n=x;f=0
  for p in range(2,x+1):
   if n%p==0:
    f+=1
    while n%p==0:n//=p
  need(f>=2)
def run():
 need(len(sys.argv)==2 or (len(sys.argv)==3 and sys.argv[2]=='--csv'))
 d=Path(sys.argv[1]).resolve(strict=True)
 for a,b in [(729,732),(733,738),(739,742)]:plateau(a,b)
 older=json.loads(Path('../extension/result.json').read_bytes())
 need(older['rows']==295384 and older['examples']['536964'][1]=='295367983758/4647072171848521415')
 hashes={}
 def exact(n,count):
  f=d/f'out{n}';hashes[n]=sha(f)
  seen=set();scores=[]
  for s in f.read_text().splitlines():
   need(re.fullmatch(r'[1-9]\d*/[1-9]\d* [1-9]\d*/[1-9]\d*',s))
   c,m=s.split();a,b=map(int,m.split('/'))
   need(a<b and math.gcd(a,b)==1 and m not in seen)
   seen.add(m);scores.append(F(c))
  need(len(scores)==count)
  scores.sort(key=lambda z:(z.numerator<<224)//z.denominator,reverse=True)
  # Adjacent exact comparisons establish order irrespective of key collisions.
  need(all(u>=v for u,v in zip(scores,scores[1:])))
  return scores
 q=exact(739,1593330)
 lo=536965
 for c,r in steps:
  need(lo<=r and q[lo-1]<F(c,10000) and q[r-1]>0)
  lo=r+1
 need(lo==len(q)+1)
 h=exact(733,931083)
 need(738**2*739*10000<102**2*733**3)
 for i in range(536964,len(h)):need(h[i]*102<q[i]*100)
 table=hashlib.sha256();example={}
 for r in range(536965,1593331):
  v=h[r-1] if r<=931083 else None
  row=f'{r},{v or ""},{q[r-1]}\n'
  if r in [536965,700000,931083,931084,1000000,1003054,1500000,1593330]:example[r]=row.strip().split(',')[1:]
  table.update(row.encode())
  if len(sys.argv)==3:sys.stdout.write(row)
 def test(row):
  args=row.split()
  need(len(args)==9 and all(re.fullmatch(r'(?:[0-9]*\.)?[0-9]+',s)for s in args) and args[2]=='0')
  a,b=map(int,args[:2]);need(743<=a<=b<=19999)
  out=subprocess.run([d/'lower',*args],capture_output=True,text=True,check=True).stdout
  u,v,hits,*entries=map(int,out.split())
  need(0<hits<=min(u*v,11000000))
  stream=iter(entries);group=list(zip(stream,stream,strict=True))
  prev,tot=3001,0
  for j,k in group:
   need(1<=j<prev and tot<k<=hits)
   prev,tot=j,k
  want=needs(b);counts=[max([n for j,n in group if j>=z]+[0])for z,k in want]
  need(all(x>=k for x,(z,k)in zip(counts,want,strict=True)))
  return a,b,counts,hashlib.sha256(out.encode()).hexdigest()
 trials=Path('trials.txt').read_text().splitlines()
 with ThreadPoolExecutor(int(os.getenv('JOBS','4')))as pool:checks=list(pool.map(test,trials))
 for n in range(743,20000):need(any(a<=n<=b for a,b,_,_ in checks))
 if len(sys.argv)==2:
  print(json.dumps(dict(hashes=hashes,rows=len(q)-536964,body_sha=table.hexdigest(),examples=example,checks=checks),indent=1))
if __name__=='__main__':run()

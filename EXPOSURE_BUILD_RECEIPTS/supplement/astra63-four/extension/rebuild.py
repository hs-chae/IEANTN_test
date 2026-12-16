"""Recover every rank endpoint. Only the explicitly listed inputs are read."""
import hashlib,os,sys,subprocess,math,json,re
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from fractions import Fraction as F

def need(b):
 if not b:raise ArithmeticError('witness check failed')
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
from fractions import Fraction as F
from math import isqrt
def needs(b):
 h=b.bit_length()-1
 g=F(693*h,1000)+F(2*(b-2**h),b+2**h)
 mult=max(F(1),F(isqrt(b*10**6)+1,27000)*F(66,10)/g)*F(732,729)
 return [(int(-(-c*mult//1)),k)for c,k in [(540,300000),(409,350000),(309,400000),(216,450000),(131,500000),(54,536964)]]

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
 for a,b in [(625,630),(631,640),(641,642),(729,732)]:plateau(a,b)
 older=json.loads(Path('../large/result.json').read_bytes())
 need(older['first'][-1][1]==241580 and older['selected']['241580'][2]==625)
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
  return sorted(scores,reverse=True)
 q=exact(729,536964)
 for lo,(c,r) in zip([241581,300001,350001,400001,450001,500001],[(540,300000),(409,350000),(309,400000),(216,450000),(131,500000),(54,536964)],strict=True):
  need(q[lo-1]<F(c,10000) and q[r-1]>0)
 for i,v in enumerate(exact(641,659207)[241580:536964],241580):need(v>=q[i])
 h=exact(631,382411)
 need(640**2*729*10000<110**2*631**3)
 for i in range(241580,len(h)):need(h[i]*11<q[i]*10)
 table=hashlib.sha256();example={}
 for r in range(241581,536965):
  v=h[r-1] if r<=382411 else None
  row=f'{r},{v or ""},{q[r-1]}\n'
  if r in [241581,300000,382411,382412,390000,400000,500000,536964]:example[r]=row.strip().split(',')[1:]
  if len(sys.argv)==3:sys.stdout.write(row)
  table.update(row.encode())
 def test(row):
  args=row.split()
  need(len(args)==9 and all(re.fullmatch(r'(?:[0-9]*\.)?[0-9]+',s)for s in args) and args[2]=='0')
  a,b=map(int,args[:2]);need(643<=a<=b<=11999)
  out=subprocess.run([d/'lower',*args],capture_output=True,text=True,check=True).stdout
  u,v,hits,*entries=map(int,out.split())
  need(0<hits<=min(u*v,6000000))
  stream=iter(entries);group=list(zip(stream,stream,strict=True))
  prev,tot=2001,0
  for j,k in group:
   need(1<=j<prev and tot<k<=hits)
   prev,tot=j,k
  want=needs(b);counts=[max([n for j,n in group if j>=z]+[0])for z,k in want]
  need(all(x>=k for x,(z,k)in zip(counts,want,strict=True)))
  return a,b,counts,hashlib.sha256(out.encode()).hexdigest()
 trials=Path('trials.txt').read_text().splitlines()
 with ThreadPoolExecutor(int(os.getenv('JOBS','4')))as pool:checks=list(pool.map(test,trials))
 for n in range(643,12000):need(729<=n<=732 or any(a<=n<=b for a,b,_,_ in checks))
 if len(sys.argv)==2:
  print(json.dumps(dict(hashes=hashes,rows=len(q)-241580,body_sha=table.hexdigest(),examples=example,checks=checks),indent=1))
if __name__=='__main__':run()

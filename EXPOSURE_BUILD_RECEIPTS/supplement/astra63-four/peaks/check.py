"""Check exact rank data, every block and all transitions after exhaustive search."""
from pathlib import Path
import hashlib,json,sys,re
from math import isqrt
from fractions import Fraction as F
def need(b):
 if not b:raise ArithmeticError('coverage, order, arithmetic or format')
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
d=Path(sys.argv[1])
counts={739:1593330,743:2582366,751:4294203,757:7040359,761:10954131,769:17461142}
ranks=[1593330,1593331,2000000,2582366,2582367,3000000,4000000,4294203,4294204,5000000,6000000,7000000,7040359,7040360,8000000,9000000,10000000,10954131]
exact={}
for a,hits in counts.items():
 f=d/f'k{a}'
 h,*body=f.read_text().splitlines()
 n,r,border,visits=map(int,h.split());need(n==a and r==hits and 0<border<r and visits>0)
 q={}
 for i,line in zip(sorted(set([x for x in ranks if x<=r]+[r])),body,strict=True):
  k,value,j,m=line.split()
  need(int(k)==i and re.fullmatch('[1-9][0-9]*/[1-9][0-9]*',value) and 0<=int(j)<i<=int(j)+int(m)<=r)
  need(F(value)>0 and (not q or F(value)<=F(q[max(q)])))
  q[i]=value
 exact[a]=dict(count=hits,border=border,visits=visits,sha256=sha(f),scores=q)
for a,b in zip(list(counts),list(counts)[1:]+[773],strict=True):
 for j in range(a+1,b):
  need(len([p for p in range(2,j+1)if j%p==0 and all(p%i for i in range(2,isqrt(p)+1))])>1)

 need(F(b-1,a)<F(101,100) and F(769,743)*101**2<103**2)
need(exact[739]['scores'][1593330]==json.loads(Path('../million/result.json').read_text())['examples']['1593330'][1])
bands=[(743,1593331,2582366,390),(751,2582367,4294203,390),(757,4294204,6000000,390),
 (757,6000000,7040359,350),(761,7000000,8000000,350),(761,8000000,9000000,250),
 (761,9000000,10000000,160),(761,10000000,10954131,76)]
for a,r,k,c in bands:
 need(F(exact[a]['scores'][r])*101<c*F(100,10000))
need(F(390,10000)*F(245,1000)<F(1,100))
rules=[(390,6000000),(350,8000000),(250,9000000),(160,10000000),(76,10954131)]
def req(b):
 h=b.bit_length()-1
 low=F(693*h,1000)+F(2*(b-2**h),b+2**h)
 factor=max(F(1),F(isqrt(b*10**6)+1,1000)*F(245,1000)/low)
 return [int(-(-c*factor//1))for c,k in rules]
rows=[];last=772
for l in Path('trials.txt').read_text().splitlines():
 v=l.split()
 need(len(v)==9 and all(re.fullmatch(r'(?:[0-9]*\.)?[0-9]+',s)for s in v) and v[2]=='0')
 a,b=map(int,v[:2]);need(last+1==a<=b<=19999);last=b
 f=d/'bestrows'/str(a)
 u,w,hits,*x=map(int,f.read_text().split())
 need(0<hits<=min(u*w,32000000))
 group=list(zip(x[::2],x[1::2],strict=True));pr,n=3001,0
 for i,t in group:
  need(0<i<pr and n<t<=hits);pr,n=i,t
 cut=req(b)
 valid=[max([k for j,k in group if j>=i]+[0])for i in cut]
 need(all(x>=r for x,(_,r)in zip(valid,rules,strict=True)))
 rows.append([a,b,cut,valid,sha(f)])
need(last==19999)
tail=json.loads(Path('tail.json').read_text())
need(tail['count']==1710 and F(tail['lower'])>F(1,100))
print(json.dumps(dict(anchors=exact,blocks=rows,tail_sha=sha(Path('tail.json'))),indent=1))

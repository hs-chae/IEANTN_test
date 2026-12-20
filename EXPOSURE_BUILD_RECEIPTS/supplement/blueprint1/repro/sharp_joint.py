"""Compare exact strict caps on 3610 LCM rays with the finite construction. See report for analytic continuation."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
from lcm_check import component,ast
def verify():
 src=load(study/'sources.json.gz')
 k,=[s for s in src['dirs']if digest(('blue-anon-v1-'+s).encode())[:6]=='c8f10d']
 f=src['dirs'][k][-1];b=src['objects'][f['extra']].encode()
 need(digest(b)==f['extra'],'small bridge source')
 data={a['n']:[F(x)for x,y in a['top'][:10]]for file in ['divisor','more-divisors','supplementary']for a in map(decode,(study/(file+'.jsonl')).read_bytes().splitlines())}
 k0=173;universe=set();profiles={}
 for line in b.splitlines():
  need(len(line)<20000 and all(x in b'()[]0123456789, ' for x in line),'row')
  n,h,items=ast.literal_eval(line.decode())
  need(k0==n<=h<512,'range')
  k0=h+1
  if n in {173,179,181,191,193,361,367,373}:
   need(not any(n<p**e<=h for p in range(2,h+1)if all(p%t for t in range(2,math.isqrt(p)+1))for e in range(1,10)),'constant block')
   vals=data[n]
  else:
   gains={}
   for u,w in items:
    a,c=math.prod(w),math.prod(u)
    need(0<a<c and math.gcd(a,c)==1,'reduced')
    d=F(1)
    for li,sgn in [(w,1),(u,-1)]:
     for p,j in Counter(li).items():d*=F(*component(n,h,p,j*sgn))
    gains[a,c]=n*(d-1)
   vals=sorted(gains.values(),reverse=True)[:10]
  if n>=197:need(len(vals)==10 and all(a>=b for a,b in zip(vals,data[361],strict=True)),'lower')
  for j in range(n,h+1):profiles[j]=[g*j/n for g in vals]
 need(k0==512,'end')
 caps=load(study/'profile.json')
 need(max(data[361][:5])<F('.260692')and max(data[361][5:])<F('.218297'),'dominance')
 tail=data[361].copy();positive=0;starts={}
 for N in range(361,0,-1):
  v=profiles.get(N,[])
  for j in range(10):
   tail[j]=min(tail[j],v[j]if j<len(v)else 0)
   q=caps[str(N)]
   need(tail[j]==(F(q[j])if j<len(q)else 0),'lower and upper differ')
   if tail[j]>0:positive+=1;starts[j+1]=N
 return dict(positive=positive,total=3610,first=starts,table=digest((study/'profile.json').read_bytes()),extraSHA256=f['extra'])
if __name__=='__main__':print(json.dumps(verify(),sort_keys=True,indent=1))

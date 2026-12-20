from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def resolve(k):
 mp=load(study/'mapping.json')
 cand=[(u,a)for u,a in mp.items() if a and (a.startswith(k) or u==k)]
 need(len(cand)==1,'ambiguous or absent assignment')
 u,a=cand[0];trial=next(k for k in load(study/'runs.json.gz')['trials']if k.rsplit('-',1)[0]==u)
 return a,trial
def show(k,n,f):
 a,t=resolve(k)
 need(n in range(1,5),'1–4 only')
 if f=='decision':return load(study/'adjudication.json')[a]
 if f=='trace':return load(study/'pathways.json')[a]
 if f in list('ANDX'):return load(study/'reviews.json.gz')[a][f]
 if f=='replay':return load(study/'recheck.json.gz')[a][n-1]
 if f=='calls':return load(study/'runs.json.gz')['trials'][t]['calls']
 if f=='paths':
  z=load(study/'trace.json.gz')
  return [[r['n'],[z['names'][i]for i in r['ids']]]for r in z['calls'][t]if r['turn']in (2*n-1,2*n)]
 masked=f.startswith('masked/')
 z=load(study/('masked.json.gz'if masked else 'sources.json.gz'))
 d=z['dirs'][a][n-1]if masked else z['dirs'][t][2*n-1]
 f=f.removeprefix('masked/')
 if f=='list':return d
 h=d[f];s=z['objects'][h];need(digest(s.encode())==h,'source')
 return s
if __name__=='__main__':
 a,n,f=sys.argv[1:]
 x=show(a,int(n),f)
 if isinstance(x,str):sys.stdout.buffer.write(x.encode())
 else:print(json.dumps(x,indent=2,ensure_ascii=False))

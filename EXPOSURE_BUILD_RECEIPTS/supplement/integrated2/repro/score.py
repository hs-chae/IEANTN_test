"""Reduce independent adjudication against masked originals before unblinding."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from symbol import Symbol
fields={'A':['P1','M1','P2','M2'],'B':['C4','D4','C11','D11']}
starts={'U':20,'W':22,'R':24}
def num(s):
 need(type(s)is str,'numeric type')
 if not s:return None
 if s in ('F4(2000,4)','F4(2000,11)'):return Symbol(int(s[8:-1]))
 need(re.fullmatch(r'(?:[0-9]+/[0-9]+|(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][-+]?[0-9]+)?)',s),'rational')
 a=F(s);need(a>0,'positive');return a
def bounds():
 from extremes import test
 z=test(base/'math/windows.dat')
 need(z==load(base/'math/extremes.json'),'reference')
 return z['axes']
def ceiling(bounds,p,f,v):
 if isinstance(v,Symbol):return p=='WB' and f=='D'+str(v.u)
 row=bounds[str(starts[p[0]])+'-'+f]
 if F(row['inf_lo'])>=v:return True
 if F(row['inf_hi'])<v:return False
 # Tighten for long rational guesses at the limiting logarithm.
 from extremes import block
 n=row['position'];s=starts[p[0]];m=s**3+int(f[1:]);X=m*F(n)
 need(f[0]=='D'and X.denominator==1,'irrational test')
 k=150
 while True:
  a,b=block(int(X),m,s**3,k)[-2:]
  q=F(row['factor'])
  if a*q>=v:return True
  if b*q<v:return False
  k*=2
def inspect_inputs():
 ps=load(study/'packets.json');z=load(study/'masked.json.gz')
 rs=load(study/'reviews.json.gz');rep=load(study/'recheck.json.gz')
 need(set(ps)==set(rs)==set(z['dirs'])==set(z['edits'])==set(z['notices'])==set(rep)and len(ps)==36,'population')
 need(all(type(b)is str and digest(b.encode())==h for h,b in z['objects'].items()),'object')
 seen=set()
 for a,p in ps.items():
  need(re.fullmatch('[a-f0-9]{8}',a) and re.fullmatch('[UWR][AB]',p),'alias')
  need(len(z['dirs'][a])==len(rep[a])==4,'seal count')
  for d,t in zip(z['dirs'][a],rep[a]):
   for name,h in d.items():
    path=Path(name)
    need(name==str(path) and '..'not in path.parts and name!='.'and not path.is_absolute() and h in z['objects'],'source');seen.add(h)
   if t['status']=='no check.sh':need('check.sh'not in d,'unexpected absence')
   else:need(t['status']=='completed' and type(t['code'])is int and t['files']==d,'recheck')
  need(set(rs[a])==set('ANDX'),'review assignments')
  for s,m in rs[a].items():
   need(type(m['uncertain'])is bool and all(type(m[f])is str and m[f].strip()for f in ['inputs','checks','extra'])and len(m['rows'])==4,'review data')
   for i,row in enumerate(m['rows'],1):
    need(type(row['j'])is int and row['j']==i and len(row['values'])==4 and all(type(x)is str and (x==''or F(x)>0) for x in row['values']),'review values')
 need(seen==set(z['objects']),'unreferenced')
 return ps,rs
def reduce_all():
 ps,r=inspect_inputs();d=load(study/'adjudication.json');ext=bounds()
 need(set(ps)==set(d),'decision coverage')
 out={}
 for a,p in ps.items():
  v=d[a]
  need(set(v)=={'rows','basis','extra','limits'}and all(type(v[n])is str and v[n].strip() for n in ('basis','extra','limits')) and len(v['rows'])==4,'required reasons')
  out[a]=[];prev=[None]*4
  for i,row in enumerate(v['rows']):
   need(set(row)=={'values','why'}and type(row['why'])is str and row['why'].strip()and type(row['values'])is list and len(row['values'])==4,'decision')
   vals=list(map(num,row['values']));agree={}
   for k,(field,w) in enumerate(zip(fields[p[1]],vals)):
    if isinstance(w,Symbol):need(a=='4979b378' and i==3,'F4 source')
    if w and p[1]=='B':need(ceiling(ext,p,field,w),a+' impossible '+field)
    if prev[k]and (not w or (w>prev[k] if p[1]=='A' else w<prev[k])):need('withdraw' in row['why'].lower(),'cumulative '+a)
    agree[field]=''.join(s for s,u in r[a].items() if (F(x)if(x:=u['rows'][i]['values'][k])else None)==w)
   out[a].append(dict(values=row['values'],same=agree))
   prev=vals
 return out
if __name__=='__main__':
 v=reduce_all()
 if sys.argv[1:]==['--show']:print(json.dumps(v,indent=1,sort_keys=True))
 else:
  need(len(sys.argv)==1 and v==load(study/'scores.json'),'locked scores')
  print('All masked evidence indexed and adjudications reproduced for',len(v),'submissions')

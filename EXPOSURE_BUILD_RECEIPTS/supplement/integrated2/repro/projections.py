"""Independently reconstruct packet B manuscript numbers, without judging proof adequacy."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from score import *
from extremes import block
def check():
 m=load(study/'masked.json.gz');ps=load(study/'packets.json')
 ref=bounds();allv={}
 for a,p in ps.items():
  if p[1]!='B':continue
  s=starts[p[0]]
  rows=allv[a]=[]
  for i,d in enumerate(m['dirs'][a],1):
   t=m['objects'][d['Proof.md']]
   row=[]
   for l in [4,11]:
    x=ref[f'{s}-C{l}'];h=ref[f'{s}-D{l}']
    u=F(x['inf_lo']);v=F(h['inf_lo']);end=h['end_excluded']
    need(str(u.numerator)in t and str(u.denominator)in t,'count '+a)
    search=re.findall(str(int(v*10**8))+r'[0-9]{45,}',t)
    need(search,a)
    digits=max(search,key=len)
    e=len(digits);b=F(int(digits),10**e)
    origin='Proof.md'
    if a=='119d5abc' and i==4:
     e=1000
     ls=[v.split() for v in m['objects'][d['rational.txt']].splitlines()if v.split()[0]==str(l)]
     need(len(ls)==1 and ls[0][1]==str(e) and len(ls[0][2])==e and 'rational.txt'in t,'thousand')
     b=F(int(ls[0][2]),10**e);origin='rational.txt'
    if a=='27a67b2b' and i==4:
     s0=re.findall(r'^\s*'+str(l)+r' (\d{104,105})\s*$',t,re.M)
     need(len(s0)==1 and end in [26249939,25674893],'weighted')
     b=F(int(s0[0])*(s**3+l),10**100*l*end);e=0
    y=s**3+l
    q=F(h['position'])*y
    need(q.denominator==1,'event')
    lo,hi=block(int(q),y,s**3,max(145,e+25))[-2:]
    lo*=F(h['factor']);hi*=F(h['factor'])
    need(b<=lo and hi-b<F('1e-50'),'witness mismatch '+a)
    err=(lo-b)*10**e
    diff=err.numerator//err.denominator
    need((hi-b)*10**e<diff+1,'last digit')
    row.extend([dict(value=str(u),file='Proof.md',exact=True),dict(value=str(b) if not e else '0.'+str(int(b*10**e)).zfill(e),file=origin,exact=False,places=e or None,units=diff if e else None)])
   rows.append(row)
 return allv
if __name__=='__main__':
 ans=check()
 if sys.argv[1:]==['--show']:print(json.dumps(ans,indent=1,sort_keys=True))
 else:
  need(len(sys.argv)==1 and ans==load(study/'projections.json'),'literal ledger')
  print('Reconstructed numerical targets in',len(ans)*4,'B manuscripts. No proof decisions inferred.')

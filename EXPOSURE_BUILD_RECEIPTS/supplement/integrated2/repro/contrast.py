"""Matched, field-specific estimates only. Run on locked adjudications."""
import sys,math,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from score import *
arms=['NL','full']
def clopper(w,l):
 n=w+l
 if n==0:return None
 # Exact test inversion. Round endpoints outwards to six decimals by integer bisection.
 d=10**6
 def lower(k):
  if not k:return 0
  def below(x):
   return 40*sum(math.comb(n,i)*x**i*(d-x)**(n-i) for i in range(k,n+1))<=d**n
  lo,hi=0,d
  while hi>lo+1:
   x=(lo+hi)//2
   if below(x):lo=x
   else:hi=x
  return lo
 return [lower(w)/d,(d-lower(l))/d]
def sort_pair(a,b,low):
 if a is None or b is None:return 'neither' if a==b else 'NL only' if b is None else 'full only'
 return 'tie' if a==b else 'NL' if (a<b)==low else 'full'
def pareto(v,lo):
 def dominates(x,y):
  return x!=y and all(a<=b if lo else a>=b for a,b in zip(x,y))
 return sorted(k for k,y in v.items()if not any(dominates(x,y)for x in v.values()))
def frontiers(q,p):
 f=fields[p]
 result={}
 for size in range(1,5):
  for mask in itertools.combinations(range(4),size):
   data={k:[v[i]for i in mask]for k,v in q.items()if all(v[i] for i in mask)}
   names=','.join(f[i]for i in mask)
   one={}
   for title,keep in [('available',data),('exact',{k:v for k,v in data.items()if sum(bool(x)for x in q[k])==size})]:
    one[title]={a:pareto({k:v for k,v in keep.items() if a=='all'or k.split('-')[1]==a},p=='A')for a in arms+['all']}
   result[names]=one
 return result
def compare(q,p,ids):
 comparisons={}
 for i,f in enumerate(fields[p]):
  t={k:v[i]for k,v in q.items()};who={b:sort_pair(t[b+'-NL'],t[b+'-full'],p=='A')for b in ids}
  counts={name:list(who.values()).count(name)for name in ('NL','full','neither','tie','NL only','full only')}
  missing={a:sum(t[b+'-'+a]is None for b in ids)for a in arms}
  best={}
  for a in arms:
   vals={b+'-'+a:t[b+'-'+a]for b in ids if t[b+'-'+a]}
   top=(min if p=='A' else max)(vals.values(),default=None)
   best[a]={'value':str(top)if top else '', 'keys':sorted(k for k,v in vals.items()if v==top)}
  comparisons[f]=dict(pair=who,counts=counts,missing=missing,best=best,ciFull=clopper(counts['full'],counts['NL']))
 joint={}
 for b in ids:
  n,g=[q[b+'-'+a]for a in arms]
  joint[b]=('missing'if not all(n+g)else 'tie'if n==g else 'incomparable'if len(ids2:=pareto({'NL':n,'full':g},p=='A'))>1 else ids2[0])
 return dict(coordinates=comparisons,fronts=frontiers(q,p),complete=joint)
def contrast():
 a=load(study/'mapping.json')
 r=reduce_all();need(r==load(study/'scores.json'),'prelock')
 packets=load(study/'packets.json')
 need(set(a)=={u+str(i)+'-'+b for u in 'UWR'for i in range(1,7)for b in arms},'blocks')
 used=[x for x in a.values()if x]
 need(len(used)==len(set(used))==len(r)and set(used)==set(r),'mapping')
 results={}
 for u in 'UWR':
  for p in 'AB':
   ids=[u+str(i+(3 if p=='B' else 0))for i in (1,2,3)]
   keep={k:h for k,h in a.items()if k[:2]in ids}
   need(all(not h or packets[h]==u+p for h in keep.values()),'eligibility')
   need(all(bool(a[b+'-NL'])==bool(a[b+'-full'])for b in ids),'pair attrition')
   results[u+p]=[compare({k:list(map(num,r[h][j]['values']))if h else [None]*4 for k,h in keep.items()},p,ids)for j in range(4)]
 return results
if __name__=='__main__':
 z=contrast()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1,sort_keys=True))
 else:
  need(len(sys.argv)==1 and z==load(study/'contrast.json'),'comparison drift')
  print('All 96 directional comparisons and 360 projection masks reproduced')

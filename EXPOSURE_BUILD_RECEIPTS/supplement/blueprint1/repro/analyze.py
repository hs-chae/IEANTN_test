"""Deterministic reduction. Mathematical verdicts are disclosed inputs, never computed by a text heuristic."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fractions import Fraction as F
from decimal import Decimal,localcontext
from collections import Counter
import gzip,hashlib,sys,json,os,re,math,statistics as st,datetime
base=Path(__file__).resolve().parents[1];study=base/'study'
def need(c,s):
 if not c:raise ValueError(s)
def strict(items):
 d={}
 for k,v in items:
  need(k not in d,'duplicate field');d[k]=v
 return d
def forbidden(x):raise ValueError(x)
def digest(x):return hashlib.sha256(x).hexdigest()
def decode(x):return json.loads(x,object_pairs_hook=strict,parse_constant=forbidden)
def load(p):
 raw=p.read_bytes()
 return decode(gzip.decompress(raw)if p.suffix=='.gz'else raw)
def score(x):
 if x=='':return None
 if x=='z>=zeta':
  with localcontext() as ctx:
   ctx.prec=85
   return Decimal('80789803.8626131001273892001011925488656823463121084875').ln(),0
 if x=='x>alpha':
  with localcontext() as ctx:
   ctx.prec=85
   return Decimal('38358837682.217926365144657728785').ln(),1
 m=re.fullmatch(r'(x|z|t)(>=|>)(e\*)?([0-9]+(?:[./][0-9]+)?)',x)
 need(m is not None,'invalid threshold '+x)
 a,b,e,v=m.groups()
 y=F(v);need(y>0 and not(e and a=='t'),'threshold')
 with localcontext() as ctx:
  ctx.prec=85
  z=Decimal(y.numerator)/Decimal(y.denominator)
  return (z if a=='t' else z.ln()+int(bool(e)),int(b=='>'))
def triple(t):
 need(type(t)is list and len(t)==3,'triple')
 n,c,r=t
 need(type(n)is int and n>0 and type(r)is int and r>0 and type(c)is str and re.fullmatch('[0-9]+(?:[./][0-9]+)?',c)and F(c)>0,'triple fields')
 return n,F(c),r
def front(data):
 z={}
 for k,t in data:
  a=triple(t);z.setdefault(a,set()).add(k)
 ans=[]
 for (n,c,r),keys in sorted(z.items()):
  if not any(m<=n and b>=c and s>=r and (m,b,s)!=(n,c,r) for m,b,s in z):ans.append([n,str(c),r,sorted(keys)])
 return ans
def sign(w,l):
 n=w+l
 return str(min(F(1),F(2*sum(math.comb(n,i) for i in range(min(w,l)+1)),2**n)))
def compare(pairs,less=False):
 count=Counter()
 for a,b in pairs:
  if a==None or b==None:count['neither' if a==b else 'NLonly' if b==None else 'Fullonly']+=1
  else:count['equal' if a==b else 'NL' if (a<b)==less else 'Full']+=1
 c={k:count[k]for k in ['NL','Full','equal','NLonly','Fullonly','neither']}
 c['two_sided_sign_both']=sign(c['NL'],c['Full']);c['two_sided_sign_coverage']=sign(c['NLonly'],c['Fullonly'])
 return c
def cap(v):
 if v=='':return None
 q=v.removeprefix('open:')
 if q.startswith('M('):
  from envelope import sym
  return sym(q),int(q==v)
 need(re.fullmatch(r'[0-9]+(?:[./][0-9]+)?',q) and F(q)>0,'bound '+v)
 return F(q),int(q==v)
def fmtcap(x):
 return ((''if x[1]else 'open:')+str(x[0])) if x else ''
from counts import Count,countval
def metrics(z):
 l,r=z['L'],z['R']
 vals=[triple(x)for x in l['triples']]
 m=dict(earliest=int(l['first'])if l['first']else None,positive=score(r['first']),unit=score(r['unit']))
 for n in [10**6,10**12]:
  suffix='6' if n==10**6 else '12'
  m['gain'+suffix]=max([x for x in [cap(l['c'+suffix]),*((b,1)for a,b,s in vals if a<=n)]if x],default=None)
  m['count'+suffix]=max([countval(l['r'+suffix]),*(countval(str(s)) for a,b,s in vals if a<=n and b>=F(1,10))])or None
 for i in ['100','400']:m['slope'+i]=cap(r['a'+i])
 a=z['A']
 m['half']=score(a['half'])
 for name in ['b100','b400','b4000']:m[name]=cap(a[name])
 return m
def analyze(z,keys):
 res={}
 for u in 'UWR':
  uk=[k for k in keys if k.startswith(u)]
  data=[]
  for i in range(4):
   cp={k:{a:z[k][a]['rows'][i]for a in 'LRA'}for k in uk}
   profiles={k:metrics(t)for k,t in cp.items()}
   pairs=[tuple(next(k for k in uk if k.startswith(u+str(q)+'-'+a+'-'))for a in ['NL','full']) for q in range(1,7)]
   rates={};pts={}
   for a in ('NL','full'):
    take=[k for k in uk if k.split('-')[1]==a]
    rates[a]=[sum(cp[k][q][b]for k in take)for q,b in [('L','ray'),('R','ray'),('R','quant')]]+[sum(bool(cp[k]['R']['unit'])for k in take)]
    pts[a]=front((k,v)for k in take for v in cp[k]['L']['triples'])
   pts['joint']=front((k,v)for k in uk for v in cp[k]['L']['triples'])
   ax={a:front((k,v)for k in uk if a=='joint'or k.split('-')[1]==a for v in cp[k]['A']['triples'])for a in ['joint','NL','full']}
   dif={metric:compare([(profiles[k][metric],profiles[h][metric])for k,h in pairs],metric in ['earliest','positive','unit','half'])for metric in next(iter(profiles.values()))}
   thresholds={}
   for k,m in profiles.items():
    thresholds[k]={q:(cp[k]['A']['half']if q=='half'else cp[k]['R']['first' if q=='positive' else 'unit'] if q in ['positive','unit'] else fmtcap(w) if isinstance(w,tuple)else w.s if isinstance(w,Count) else w)for q,w in m.items()}
   data.append(dict(rates=rates,constant=pts,intervals=ax,paired=dif,values=thresholds))
  res[u]=data
 return res
def validate(z,keys):
 need(set(z)==set(keys),'verdict coverage')
 small=load(study/'profile.json')
 for k in keys:
  need(len(z[k]['A']['rows'])==4,'interval checkpoints')
  for j,v in enumerate(z[k]['A']['rows'],1):
   need(type(v['j'])is int and v['j']==j and v['frontier'].strip()and isinstance(v['blocked'],str),'interval review')
   score(v['half'])
   for n,c,r in map(triple,v['triples']):need(r==1 and c<1,'interval triple')
   for t in ['b100','b400','b4000']:
    q=cap(v[t]);need(not q or q[0]<1,'interval upper limit')
    if q and q>=(F(1,2),1):need(v['half']and score(v['half'])<=score('t>='+t[1:]),'implied half '+k)
  for a in 'LR':
   v=z[k][a];need(len(v['rows'])==4,'timeline')
   for i,t in enumerate(v['rows'],1):
    need(t['j']==i and type(t['j'])is int and all(type(t[c])is bool for c in ['ray','quant']) and type(t['triples'])is list and all(type(t[c])is str for c in ['first','unit','frontier','blocked']),'invalid claim record')
    need(bool(t['first'])==t['ray'] and (not t['quant']or t['ray']),'ray status '+k+a+str(i))
    if a=='L':
     need(not t['unit'] and t['ray']==t['quant'] and (not t['triples']or t['ray']),'L status')
     for n in ['6','12']:
      v=cap(t['c'+n]);count=t['r'+n]
      countval(count)
      need(not (v or count) or t['ray'] and int(t['first'])<=10**int(n),'inconsistent bound')
     for n,c,r in map(triple,t['triples']):
      if n<=361:
       upper=small[str(n)]
       need(len(upper)>=r and c<F(upper[r-1]),'small exclusion '+k)
     if t['first']:
      need(re.fullmatch('[1-9][0-9]*',t['first']) and all(triple(c)[0]>=int(t['first']) for c in t['triples']),'L first')
    else:
     need(not t['triples'] and (not t['unit']or t['quant']and score(t['unit'])>=score(t['first'])),'R status')
     score(t['first'])
     for n in ['100','400']:
      v=cap(t['a'+n])
      need(not v or v[0]<=14 and t['unit'] and score(t['unit'])<=score('t>='+n),'inconsistent correction '+k)
    need(t['frontier'].strip(),'empty text')
def main():
 from verify import check
 trials,reviews=check()
 z=load(study/'verdicts.json');keys=sorted(trials)
 validate(z,keys)
 need(digest((study/'verdicts.json').read_bytes())==(study/'rank.sha256').read_text().split()[0],'rank lock')
 ans=analyze(z,keys)
 text=json.dumps(ans,ensure_ascii=False,indent=2,sort_keys=True)+'\n'
 if sys.argv[1:]==['--show']:print(text,end='')
 elif len(sys.argv)!=1 or text!=(study/'summary.json').read_text():raise ValueError('summary mismatch')
 else:print('36 participants, 144 checkpoints, L/R/A projections match')
if __name__=='__main__':main()

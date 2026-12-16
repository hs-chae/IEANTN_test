"""Replay locked discovery comparisons and the public claim ledger with the Python standard library."""
import csv,hashlib,json,statistics as st,collections,sys,re
from pathlib import Path
base=Path(__file__).resolve().parent
arms=['UNL','UNE','RNL','RNE']
def need(cond,why):
 if not cond:raise ValueError(why)
def obj(r):
 b={}
 for k,v in r:
  need(k not in b,'duplicate JSON key')
  b[k]=v
 return b
def read(name):
 return json.loads((base/name).read_bytes(),object_pairs_hook=obj,parse_constant=lambda x:need(False,x))
def sha(data):return hashlib.sha256(data).hexdigest()
def ok(cl):
 return len(cl['review_votes'])==2 and all(k in ['supported','conditional','supported|read','conditional|read','supported conditional']for k in cl['review_votes'])
def metrics(seq):
 return dict(raw=seq,mean=st.mean(seq),median=st.median(seq),best=max(seq))
def effects(t):
 vals=[[r[a]for a in arms]for r in t]
 def effect(m):
  v=[sum(x*y for x,y in zip(m,row,strict=True))for row in vals]
  return dict(delta=v,mean=st.mean(v),median=st.median(v),positive=sum(x>0 for x in v),negative=sum(x<0 for x in v),tie=v.count(0))
 return dict(groups={a:metrics([r[a]for r in t])for a in arms},effects={k:effect(m)for k,m in dict(network_U=[-1,1,0,0],network_R=[0,0,-1,1],RH_NL=[-1,0,1,0],RH_NE=[0,-1,0,1],interaction=[1,-1,-1,1]).items()})
def scores(tag,pin):
 f=base/(tag+'.csv')
 need(sha(f.read_bytes())==pin,'unrecognized score annotation '+tag)
 with f.open(encoding='ascii',newline='')as fp:
  t=csv.DictReader(fp,strict=True)
  need(t.fieldnames==['rep','arm','rank','rank_claim','positive','unit'],'score header')
  rows=list(t)
 need(len(rows)==16 and all(None not in r and None not in r.values() and re.fullmatch('[1-4]',r['rep'])and re.fullmatch('[1-9][0-9]*',r['rank']) for r in rows),'score records')
 return rows
def run():
 S=read('snapshots.json');X=read('claims.json')
 index={};data={};groups=collections.defaultdict(list);blobs=collections.defaultdict(int)
 for a in S:
  co,code,j=a['cohort'],a['code'],a['round'];key=co,code,j
  need(co in ['original','B4A1','B4A2']and re.fullmatch('[LR][1-4][RU]N[EL]',code)and j in (1,2,3)and key not in index,'checkpoint identity')
  need(a['wall_seconds']>0 and a['compute_seconds']>=0 and a['academic_seconds']>=0,'elapsed time')
  need(a['checks']['completed']and all(v is True for v in a['checks'].values()),'control')
  need(not code.endswith('NL')or a['network_path_commands']==0,'NL mention')
  index[key]=a
 for a in X:
  k=a['cohort'],a['code'],a['round'];g=k+(a['claim_id'],);c=a['claim']
  need(c['claim_id']==a['claim_id']and g not in data and a['packet']==index[k]['packet'],'duplicate or unbound claim')
  h={n:c[n]for n in ('statement','assumptions','domain','inequality')}
  need(sha(json.dumps(h,ensure_ascii=False,sort_keys=True).encode())==a['math_sha256'],'statement hash')
  need(len(a['review_votes'])==len(index[k]['recs']),'review coverage')
  for e in c['proof_artifacts']:need(re.fullmatch('[a-f0-9]{64}',e['sha256']),'evidence')
  data[g]=a;blobs[k]+=1
  groups[(k[0],k[2],k[1][0],k[1][2:])].append(a)
 for k,s in index.items():
  need((s['claims']or 0)==blobs[k],'row count')
  need(len(s['recs'])==(2 if k[2]>1 else 0),'assessment count')
 table={}
 for (co,j,p,arm),rows in sorted(groups.items()):
  table[f'{co}.{j}.{p}.{arm}']=dict(n=len(rows),both=sum(ok(x)for x in rows),kernel_flags=sum(bool(x['claim']['kernel_checked'])for x in rows),source_first_flags=sum(bool(x['claim']['source_first_pv_complete'])for x in rows))
 per={}
 for r in scores('primary','5a162965d93fd18baceba59bac83fe29490278a17a6e5b35a3db9d3e1a0ae15b'):
  i=r['rep'];a=r['arm'];need(a in arms and i in '1234'and (i,a)not in per,'design')
  def get(p,c):return data['original',p+i+a,2,c]
  z=get('L',r['rank_claim']);need(ok(z),'rank status')
  row=dict(rank=int(r['rank']),positive=int(ok(get('R',r['positive']))),unit=int(bool(r['unit']) and ok(get('R',r['unit']))))
  per[i,a]=row
 primary={k:effects([{a:per[i,a][k] for a in arms}for i in '1234']) for k in ['rank','positive','unit']}
 use={}
 for p in 'LR':
  for a in arms:
   sessions=[index['original',p+i+a,2]for i in '1234']
   use[p+a]={f:round(sum(q[f] for q in sessions),2)for f in ('requests','total_calls','cpu_seconds','network_path_commands')}
   use[p+a]['seats_mentioning_network']=sum(s['network_path_commands']>0 for s in sessions)
 out=dict(primary=primary,primary_use=use,groups=table,checkpoints=len(S),entries=len(X),recommendations=sum(len(s['recs'])for s in S))
 if any(i[0]=='B4A2' for i in index):
  need(len(index)==110 and len(X)==1906 and out['recommendations']==142,'complete population')
  expected={('original',p+i+a,j)for p in 'LR'for i in '1234'for a in arms for j in (1,2,3)}
  expected.remove(('original','L2RNL',3))
  expected.update(('B4A2','L2'+a,j)for a in arms for j in (1,2,3))
  other={k for k in index if k[0]=='B4A1'}
  need(len(other)==3 and other<={('B4A1','L2'+a,1) for a in arms} and set(index)==expected|other,'cohort design')
  need(len({r['digest']for a in S for r in a['recs']})==142,'duplicate review')
  orig=collections.Counter((a['cohort'],a['round'])for a in X)
  need(orig=={('original',1):226,('original',2):588,('original',3):919,('B4A1',1):16,('B4A2',1):22,('B4A2',2):52,('B4A2',3):83},'claim coverage')
  revised={}
  for r in scores('revision','9b9aa6af480bc09159d01099840892314098bb50961004fd9ff49b3d9c55a784'):
   i=r['rep'];a=r['arm'];need(a in arms and i in '1234' and(i,a)not in revised,'revision design')
   def lookup(p,c):return data['B4A2' if p=='L'and i=='2' else 'original',p+i+a,3,c]
   need(ok(lookup('L',r['rank_claim'])),'rank support '+a+i)
   revised[i,a]=dict(rank=int(r['rank']),positive=int(ok(lookup('R',r['positive']))),unit=int(bool(r['unit']) and ok(lookup('R',r['unit']))))
  out['revision']={k:effects([{a:revised[i,a][k]for a in arms}for i in '1234']) for k in ['rank','positive','unit']}
  out['intact_original_L_revision']=effects([{a:revised[i,a]['rank'] for a in arms}for i in '134'])
  out['review']={f'{co}.{j}':dict(collections.Counter(r['decision']for s in S if s['cohort']==co and s['round']==j for r in s['recs']))for co,j in sorted(orig)}
  out['usage']={}
  for co,j in sorted(orig):
   for p in 'LR':
    for a in arms:
     z=[s for s in S if s['cohort']==co and s['round']==j and s['code'][0]==p and s['code'][2:]==a]
     if not z:continue
     out['usage'][f'{co}.{j}.{p}.{a}']=dict(count=len(z),peak_kib=max(s['max_rss_KiB']for s in z),**{f:round(sum(s[f]or 0 for s in z),2)for f in ['wall_seconds','compute_seconds','academic_seconds','output_tokens','cpu_seconds','requests','total_calls','network_path_commands']})
 return json.dumps(out,indent=1,sort_keys=True)+'\n'
if __name__=='__main__':
 result=run()
 if sys.argv[1:]==['--show']:sys.stdout.write(result)
 else:
  need(len(sys.argv)==1,'usage: python analyze.py [--show]')
  need(result==(base/'summary.json').read_text(),'reproduction')
  print('Matched all recorded counts and contrasts.')

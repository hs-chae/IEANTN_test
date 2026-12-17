"""Verify private records, then export only scientific sources and receipt metadata."""
import sys,io,os,re,collections,datetime,hashlib,gzip,json
from pathlib import Path
sys.path.insert(0,'tools')
from freeze import *
P=ROOT/'public/study'
def seconds(a,b):return round((datetime.datetime.fromisoformat(b)-datetime.datetime.fromisoformat(a)).total_seconds(),3)
def writezip(f,d):
 raw=(json.dumps(d,sort_keys=True,ensure_ascii=False,separators=(',',':'))+'\n').encode()
 (P/f).write_bytes(gzip.compress(raw,compresslevel=9,mtime=0))
def samples():
 s=collections.defaultdict(lambda:[0,0,0])
 for t in (ROOT/'records/passive.jsonl').read_text().splitlines():
  r=json.loads(t)
  if type(r)is dict:units=r;continue
  ts,k,num,cpu,rss,n=r
  v=s[(k,num)];v[0]=max(v[0],cpu);v[1]=max(v[1],rss);v[2]+=1
 return s,units
def calls(k):
 a=R/k/'calls.jsonl'
 if not a.exists():return []
 rows=[json.loads(v,object_pairs_hook=pairs) for v in a.read_bytes().splitlines()]
 for i,x in enumerate(rows,1):
  require(x['n']==i and sha(x['reply'].encode())==x['sha256'],'output')
 return rows
def receipt(k,meter,cfg):
 base=R/k;seal=read(base/'seal.json')
 rec=read(base/'seat/receipt.json')
 require(hashfile(base/'seat/receipt.json')==seal['receipt'] and rec['model_requested']==cfg['model'] and rec['effort']=='high' and rec['cli']==cfg['cli'] and all(rec['checks'].values()) and rec['controller_sha256']==cfg['files']['tools/runtime.py'],'session '+k)
 x=read(base/'entry.json')
 rows=calls(k);require(len(rows)==seal['calls'] and (hashfile(base/'calls.jsonl') if rows else None)==seal['access'],'actions '+k)
 cp=[];trial=not x['review']
 if trial:require(len(seal['turns'])==4,'missing turn')
 for j,h in enumerate(seal['turns'],1):
  src=base/f'turn{j}.json';t=read(src)
  pp=hashfile(base/f'prompt{j}.txt')
  require(hashfile(src)==h and t['receipt']['thread']==rec['thread']and pp==t['receipt']['prompt_sha256'],'turn')
  if trial:require(pp==cfg['tasks'][k.rsplit('-',1)[0]][j-1],'assignment')
  done=[a for a in rows if a['turn']<=j]
  require(len(done)==t['total'] and [a['name']for a in done]==t['receipt']['enabled_calls'],'assignment')
  if done:require(t['access']==sha(b''.join((base/'calls.jsonl').read_bytes().splitlines(keepends=True)[:len(done)])),'content')
  for f,z in t['files'].items():require(hashfile(base/'objects'/z)==z,'object')
  cp.append(dict(j=j,at=t['utc'],begin=t['begin'],wall=seconds(t['begin'],t['utc']),prompt=pp,receipt=h,actions=t['access'],files=t['files'],tokens=t['receipt']['tokens']['total'],compactions=t['receipt']['events'].get('item/completed/contextCompaction',0)))
 act=[];papers=ROOT/'compute/papers'/x['k'];basefile=base/'broker/events.jsonl'
 events=[json.loads(v)for v in basefile.read_bytes().splitlines()] if basefile.exists() else []
 replies={e['verified_reply_sha256']:e for e in events if 'verified_reply_sha256'in e}
 counter=collections.Counter()
 for a in rows:
  r={f:a[f] for f in ('n','turn','name','at','seconds','sha256','overflow','tokens')}
  q=a['argument'];r['query_hash']=sha(q.encode());r['denied']=a.get('denied',False)
  r['access_count']=len(a['accesses']);r['access_hash']=sha(json.dumps(a['accesses'],ensure_ascii=False).encode())
  if x['arm']=='NL':require(not any(s.startswith('network/')for s in a['accesses']),'NL access')
  r['gpu']=q.startswith('#gpu\n')
  if not r['denied']:
   j=a['turn'];counter[j]+=1
   if a['name']=='paper_request':
    counter[-j]+=1
    ans=json.loads(a['reply']);r['status']=ans['status']
    if ans['status']!='invalid':
     e=replies[a['sha256']];require(ans==e['result'],'academic receipt');r['upstream']=e['accounts']
    if ans['status']=='delivered':
     doc=ans['paper'];f=papers/Path(ans['path']).name
     require(hashfile(f)==doc['sha256'] and hashfile(f.with_suffix('.txt'))==doc['text_sha256'],'paper delivery')
     r['document']={name:doc.get(name)for name in ['name','title','version','doi','url','sha256','text_sha256']}
    else:r['returned']=[{j:e.get(j)for j in ['arxiv','doi','work','title']if e.get(j)}for e in ans.get('entries',[])]
   else:
    r.update({f:a[f]for f in ['code','stdout','stderr','resource']});r['meter']=meter.get((k,a['n']))
  act.append(r)
 require(all(v<=(8 if j<0 else 20 if trial else 24)for j,v in counter.items()),'quota')
 return dict(arm=x['arm'],slot=x['slot'],hash=hashfile(base/'seal.json'),session=sha(rec['thread'].encode()),checks=rec['checks'],receipt=seal['receipt'],turns=cp,calls=act)
def sources(trials):
 data={};dirs={};skipped={}
 for k,row in trials.items():
  ds=[]
  for t in row['turns']:
   d={}
   for f,h in t['files'].items():
    file=R/k/'objects'/h
    if file.stat().st_size>3000000 or f.endswith(('.olean','.ir','.o','.so','.a','.ilean')):skipped[h]=file.stat().st_size;continue
    try:b=file.read_text(encoding='utf-8')
    except UnicodeError:continue
    if '\x00' in b:continue
    if sha(b.encode())!=h:b=file.read_bytes().decode()
    require(sha(b.encode())==h,'text')
    if re.search(r'/ryu/|/data/ivy|CODEX_HOME|auth\.json|BEGIN (OPENSSH|RSA)|discordapp|Bearer |\bsk-[a-zA-Z0-9]{18}',b,re.I):raise ValueError(('review before publication',k,f))
    data[h]=b;d[f]=h
   ds.append(d)
  dirs[k]=ds
 print('scientific objects',len(data),sum(len(x)for x in data.values()),'skipped',len(skipped))
 writezip('sources.json.gz',dict(objects=data,dirs=dirs,skipped=skipped))
def main():
 cfg=lock()
 m,units=samples()
 blocks=[json.loads(a)for a in (ROOT/'records/blocks.jsonl').read_bytes().splitlines()]
 keys=[k for v in blocks if all(v['ok'])for k in v['labels']]
 trials={k:receipt(k,m,cfg)for k in sorted(keys)}
 judges={};reviews={}
 for f in sorted(R.glob('j*/assessment.json')):
  k=f.parent.name;y=read(f)
  require(y['k']in keys,'link')
  judges[k]=receipt(k,m,cfg)
  reviews.setdefault(y['k'],{})[y['kind']]=dict(code=k,**y)
 print('receipts',len(trials),len(judges))
 if len(trials)==36 and len(judges)==72:
  require(len({x['session']for x in [*trials.values(),*judges.values()]})==108,'thread collision')
  writezip('runs.json.gz',dict(blocks=blocks,units=units,trials=trials,judges=judges))
  writezip('reviews.json.gz',reviews);sources(trials)
if __name__=='__main__':main()

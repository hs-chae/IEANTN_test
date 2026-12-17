"""After rank commit, map call-level events and tool use to hashed scientific source."""
from extract import *
from postextract import readzip
def start():
 pin=(ROOT/'records/rankcommit').read_text().strip()
 prefix='EXPOSURE_BUILD_RECEIPTS/supplement/pushed1/study/'
 for f in ['verdicts.json','summary.json','decisions.json']:
  require(sp.check_output(['git','-C',ROOT/'publication','show',pin+':'+prefix+f])==(P/f).read_bytes(),'unlocked')
 h=readzip('runs.json.gz');z=readzip('sources.json.gz')
 lookup={}
 data={};query={};summ={}
 net=ROOT/'compute/network/full'
 paths={}
 for k,v in sorted(h['trials'].items()):
  pp=ROOT/'compute/papers'/read(R/k/'entry.json')['k']
  fs={};ledger=[];summ[k]=dict();s=summ[k]
  for a,b in zip(calls(k),v['calls'],strict=True):
   require(a['sha256']==b['sha256']and sha(a['argument'].encode())==b['query_hash'],'connection')
   ids=[]
   for name in a['accesses']:
    if name not in paths:
     prefix,rel=name.split('/',1)
     path=(net if prefix=='network'else pp)/rel
     if path.is_file():paths[name]=hashfile(path)
     else:require(name.endswith('.partial'),'file');paths[name]='ephemeral broker installation'
    ids.append(lookup.setdefault(name,len(lookup)))
   q=a['argument'];txt=a['reply']
   info=dict(n=a['n'],turn=a['turn'],ids=ids)
   if a['name']=='paper_request':
    info['academic']=q
   elif not a.get('denied'):
    # No publication of arbitrary shell text or model discussion.
    if re.search(r'(^|[^A-Za-z0-9_])(/network|IEANTN\b|navigate\.py|prove\.py)',q):info['library']=True
    if a['argument'].startswith('#gpu\n'):info['gpu']=True
    if re.search(r'(^|[\s;&|])(?:lean|lake|leanc|leanchecker)(?:[\s;]|$)',q):info['lean_marker']=True
    if re.search(r'(^|[\s;&|])(?:g\+\+|gcc|clang\+\+|nvcc)(?:[\s;]|$)',q):info['compile_marker']=True
    if re.search(r'(^|[\s;&|])(?:git clone|curl |wget |ssh |pip install |nc |python3 -m pip |.*socket\.connect\()',q):info['external_marker']=True
   ledger.append(info)
  data[k]=ledger
  for tag in ['library','gpu','lean_marker','compile_marker','external_marker']:
   s[tag]=[i['n']for i in ledger if i.get(tag)]
  for pref in ['network/','papers/','papers/input/']:
   s[pref]=len({name for a in calls(k)for name in a['accesses']if name.startswith(pref)})
  s['firstLibrary']=next(([x['turn'],x['n']]for x in ledger if x.get('library')),[])
  s['note']=z['dirs'][k][-1].get('Evidence.md')
 names=sorted(lookup,key=lookup.get)
 writezip('trace.json.gz',dict(names=names,hashes=[paths[n]for n in names],calls=data))
 save(P/'uses.json',summ)
 print('trace',len(paths),sum(len(t)for t in data.values()))
 for k,r in summ.items():print(k,r['firstLibrary'],r['network/'],r['papers/input/'],r['gpu'],r['lean_marker'],r['external_marker'])
if __name__=='__main__':start()

"""Output isolation audit on private records. Deliberately no ranking or reuse inference."""
from extract import *
sys.path.insert(0,'tools/scholar')
import filtering
def audit(keys):
 pins=read(ROOT/'public/freeze.json')
 net=ROOT/'compute/network/full'
 require(hashdir(net)==pins['full'] and hashdir(ROOT/'corpus/common')==pins['papers'],'mount identity')
 sig=set((ROOT/'tools/scholar/prints').read_text().splitlines())
 docs={};table={};anomalies=[]
 common={f.relative_to(ROOT/'corpus/common'):hashfile(f) for f in (ROOT/'corpus/common').rglob('*') if f.is_file()}
 for k in sorted(keys):
  b=R/k;e=read(b/'entry.json')
  n=net.parent/e['k'];p=ROOT/'compute/papers'/e['k']
  if e['arm']=='NL':require(not n.exists(),'unexpected mount')
  else:require(hashdir(n)==pins['full'],'view')
  fs={f.relative_to(p):hashfile(f) for f in p.rglob('*') if f.is_file()}
  require(all(fs[f]==h for f,h in common.items()),'common')
  expected=common.copy();replies=calls(k);count=collections.Counter()
  for a in replies:
   if a.get('denied'):count['denied']+=1;continue
   count['overflow']+=int(a['overflow'])
   if a['name']=='paper_request':
    ans=json.loads(a['reply'])
    count[ans['status']]+=1;why=filtering.reason(a['reply'])
    if why:anomalies.append([k,a['n'],why])
    if ans['status']=='delivered':
     z=ans['paper'];path=Path(ans['path']).relative_to('/papers')
     expected[path]=z['sha256'];expected[path.with_suffix('.txt')]=z['text_sha256']
     if z['sha256']not in docs:
      content=(p/path.with_suffix('.txt')).read_text()
      overlaps=len(filtering.shingles(content)&sig)
      if overlaps>=3 or filtering.reason(content):anomalies.append([k,a['n'],'text',overlaps])
      docs[z['sha256']]=dict(shingles=overlaps,text=z['text_sha256'])
   else:
    if e['arm']=='NL':
     why=filtering.reason(a['reply'])
     if why:anomalies.append([k,a['n'],'NL output '+why])
    count['compute']+=1
   for access in a['accesses']:
    pref,rel=access.split('/',1)
    require('..'not in Path(rel).parts and not Path(rel).is_absolute(),'escape')
    if pref=='papers':require(Path(rel)in fs or rel.endswith('.partial'),'paper event '+rel)
    else:require(pref=='network'and e['arm']=='full'and (net/rel).is_file(),'read event')
  require(expected==fs,'unexpected files')
  table[k]=dict(counts=count,commonFiles=len(common),newFiles=len(fs)-len(common),export=e['arm']=='full')
 print('integrity',len(keys),len(docs),len(anomalies),anomalies[:12])
 if len(keys)==36:save(P/'access.json',dict(documents=docs,runs=table,alerts=anomalies))
if __name__=='__main__':
 b=[json.loads(x)for x in (ROOT/'records/blocks.jsonl').read_text().splitlines()]
 audit([k for a in b if all(a['ok'])for k in a['labels']])

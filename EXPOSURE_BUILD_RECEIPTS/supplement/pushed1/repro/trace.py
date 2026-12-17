"""Recalculate call→path, query and artifact links for all deliveries. No interpretation of use."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
t=load(study/'trace.json.gz');r=load(study/'runs.json.gz')['trials']
n=t['names'];h=t['hashes']
need(set(t['calls'])==set(r) and len(n)==len(h)==len(set(n)),'trace')
for k,items in t['calls'].items():
 for a,b in zip(items,r[k]['calls'],strict=True):
  paths=[n[i]for i in a['ids']]
  need((a['n'],a['turn'])==(b['n'],b['turn'])and len(paths)==b['access_count'],'action')
  need(digest(json.dumps(paths,ensure_ascii=False).encode())==b['access_hash'],'event list')
  if r[k]['arm']=='NL':need(all(f.startswith('papers/')for f in paths),'NL')
  if b['name']=='paper_request':need(digest(a['academic'].encode())==b['query_hash'],'academic query')
  if b.get('document'):
   obj=b['document'];need(obj['sha256']in h or not obj.get('name')or 'papers/'+obj['name']not in n,'document')
print(len(n),'file names and',len(t['calls']),'research routes reconcile')
docs=load(study/'access.json')['documents']
found={}
network={}
for k,items in t['calls'].items():
 paths=set()
 for a,b in zip(items,r[k]['calls'],strict=True):
  if b.get('document'):
   x=b['document'];d=x['sha256']
   need(d in docs and docs[d]['text']==x['text_sha256'],'PDF record')
   found[d]=x['text_sha256']
  for i in a['ids']:
   need(type(i)is int and 0<=i<len(n),'index')
   f=n[i];paths.add(f)
   if f.startswith('papers/paper-')and not f.endswith('.partial'):
    d=f[len('papers/paper-'):].split('.')[0]
    need(d in docs and h[i]==(d if f.endswith('.pdf')else docs[d]['text']),'requested document')
 network[k]=paths
need(set(found)==set(docs),'document coverage')
uses=load(study/'uses.json');sources=load(study/'sources.json.gz')
need(set(uses)==set(r),'use coverage')
for k,paths in network.items():
 need(uses[k]['note']==sources['dirs'][k][3].get('Evidence.md'),'notes')
 for x in ['network/','papers/','papers/input/']:
  need(sum(p.startswith(x)for p in paths)==uses[k][x],'path count')
 for tag in ['library','gpu','lean_marker','external_marker','compile_marker']:
  need([a['n']for a in t['calls'][k]if a.get(tag)]==uses[k][tag],'command tags')
need(sum(any(p.endswith('LcmDev.lean')for p in paths)for paths in network.values())==17,'strategy')
mesh=load(study/'mesh.json')
for f,v in mesh['sources'].items():
 need(digest((base/'diagnostics/unit'/f).read_bytes())==v,'GPU input')
 if f!='directed.cpp':need(sources['dirs']['R2-NL-1'][3][f]==v,'research input')
print(len(docs),'additional paper digests, evidence pointers and source identities reconcile')
for f in ['L.py','small.py','exact.py','dfs.cpp','hunt.py','many.py','more.py']:
 need(digest((base/'diagnostics/profile'/f).read_bytes())==sources['dirs']['U1-full-1'][3][f],'rank source')
need(digest((base/'diagnostics/submitted.py').read_bytes())==sources['dirs']['U3-full-1'][3]['bridge.py'],'omission source')
for o in load(study/'audit.json')['issues']:
 for location in o['locations']+o['supporting_passages']:
  q=location['path'];need(q=='paper/repro/cases.py','locator')
  lines=(base/'repro/cases.py').read_text().splitlines()
  need(location['quote']in lines[location['start_line']-1],'quote')
from attributed import records
need(set(records)==set(k[:2]for k in r),'paired attributions')
for k in r:
 a,b,_=records[k[:2]][int('-full-'in k)]
 need(all(r[k]['calls'][j-1]['n']==j for j in (a,b)),'action pointer')
p=load(study/'profile.json')
need(len(p['196'])==40 and all(p[str(n)]==p['361']for n in range(197,362)),'coordinator extension')
print('Attribution, exact proof sources, reading notes and 197–361 extension verified')
if (study/'arrays.json').is_file():
 from arrays import cases
 new=load(study/'arrays.json');ref=load(study/'arrayhashes.json')
 need(set(new)==set(ref)==set(cases),'array population')
 for k,(names,cmds) in cases.items():
  q=new[k]
  need(set(q['arrays'])==set(names)and q['arrays']==ref[k],'array mismatch')
  need([i['command'] for i in q['commands']]==cmds,'production command')
  need(all(re.fullmatch('[a-f0-9]{64}',s)for s in list(q['arrays'].values())+[i['stdout']for i in q['commands']]),'run digest')
 print('Five large array families and command receipts match')

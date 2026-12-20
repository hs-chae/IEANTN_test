"""Recalculate call→path, query and artifact links for all deliveries. No interpretation of use."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from collections import Counter
import statistics as st,datetime
t=load(study/'trace.json.gz');r=load(study/'runs.json.gz')['trials']
n=t['names'];h=t['hashes']
need(set(t['calls'])==set(r) and len(n)==len(h)==len(set(n)),'trace')
for k,items in t['calls'].items():
 for a,b in zip(items,r[k]['calls'],strict=True):
  paths=[n[i]for i in a['ids']]
  need((a['n'],a['turn'])==(b['n'],b['turn'])and len(paths)==b['access_count'],'action')
  need(digest(json.dumps(paths,ensure_ascii=False).encode())==b['access_hash'],'event list')
  need(all(type(i)is int and 0<=i<len(n)for i in a['ids']),'indices')
  if r[k]['arm']=='NL':need(all(f.startswith('papers/')for f in paths),'NL read')
  if b['name']=='paper_request':
   need(digest(a['academic'].encode())==b['query_hash'],'index request')
   if b['denied']:continue
   if b['status']=='delivered':
    x=b['document'];ref=next(z for z in load(base/'repro/catalogue.json')['files'] if z['name']==x['name'])
    need(all(x[u]==ref[u]for u in ['sha256','text_sha256','url']),'corpus file')
   for score,file,line,samplehash in b.get('returned',[]):
    need(file.endswith('.txt')and not Path(file).is_absolute()and '..'not in Path(file).parts and line>=1 and re.fullmatch('[0-9a-f]{64}',samplehash),'search row')
uses=load(study/'uses.json');sources=load(study/'sources.json.gz')
need(set(uses)==set(r),'use coverage')
for k,v in t['calls'].items():
 need(uses[k]['note']==sources['dirs'][k][7].get('Evidence.md'),'notes')
 paths={n[i]for c in v for i in c['ids']}
 for x in ['network/','papers/','papers/input/','papers/blueprint/','network/upstream/']:
  need(sum(p.startswith(x)for p in paths)==uses[k][x],'path count')
 for tag in ['library','gpu','lean_marker','external_marker','compile_marker']:
  need([a['n']for a in v if a.get(tag)]==uses[k][tag],'command tags')
print('All read events, offline requests and exposure assignments reconcile.')

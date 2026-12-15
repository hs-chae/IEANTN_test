"""Build the complete assumption index from nested formalization metadata. Do not infer proofs."""
from pathlib import Path
import hashlib,yaml,json,sys,gzip,collections,os
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def graph(n):
 nodes={};rows={};counts=collections.Counter()
 for meta in sorted((n/'IEANTN/Nodes').glob('*/*/formalization.yaml')):
  m=yaml.safe_load(meta.read_bytes());id=m['node']['id'];root=meta.parent
  if id in nodes:raise ValueError(id)
  counts[m['node']['status']]+=1
  nodes[id]=dict(path=root.relative_to(n).as_posix(),status=m['node']['status'],files={p.name:digest(p)for p in sorted(root.iterdir())if p.is_file()})
  for c in m['conclusions']:
   k=id+'.'+c['id']
   if k in rows:raise ValueError(k)
   rows[k]=dict(node=id,statement=c.get('declaration'),challenge=c.get('challenge'),direct=[t['node']+'.'+t['conclusion'] for t in c.get('imports',[])],justifications=[(a['id'],a.get('kind'),a.get('reason'))for a in c.get('justifications',[])])
 def close(k,stack):
  if k in stack:raise ValueError('cycle '+k)
  r=rows[k]
  if 'closure' not in r:
   v=set(r['direct'])
   for t in r['direct']:v.update(close(t,stack+[k]))
   r['closure']=sorted(v)
  return r['closure']
 for k in rows:close(k,[])
 return dict(node_statuses=counts,nodes=nodes,conclusions=rows,scope='Declared prerequisites through network edges only. A justification label is not a replay or a theorem axiom audit.')
if __name__=='__main__':
 v=graph(Path(sys.argv[1]));out=Path(sys.argv[2])
 b=(json.dumps(v,ensure_ascii=True,sort_keys=True,separators=(',',':'))+'\n').encode()
 if out.exists():
  if gzip.decompress(out.read_bytes())!=b:raise ValueError('index mismatch')
 else:
  with out.open('xb') as f,gzip.GzipFile(filename='',mode='wb',fileobj=f,mtime=0) as g:g.write(b)
 print(len(v['nodes']),len(v['conclusions']),sum(len(r['direct'])for r in v['conclusions'].values()),hashlib.sha256(b).hexdigest())

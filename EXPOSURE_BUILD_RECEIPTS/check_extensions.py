"""Check per-context receipts against both source files and freshly generated objects."""
from pathlib import Path
import sys,json,hashlib,gzip,os
def need(v,label):
 if not v:raise ValueError(label)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_bytes())
source=Path(sys.argv[1]);run=Path(sys.argv[2]);dest=Path(sys.argv[3])
top=read(run/'RECEIPT.json')
need(top['status']=='PASS_ALL_SELECTED_FRESH_SOURCE_ONLY_CONTEXTS_EXACT_TYPES_STD3' and top['application_object_inputs'] is False,'scope')
need(sha(source/'reproduce.py')==top['reproducer_sha256'],'producer')
locks=[f.name for f in source.glob('*LOCK*.json') if sha(f)==top['source_lock_sha256']]
need(len(locks)==1,'lock')
contexts={};seen=set();total=0
for reference in top['results']:
 k=reference['context'];c=run/k
 need(k==Path(k).name and k not in contexts and sha(c/'RECEIPT.json')==reference['receipt_sha256'],k)
 q=read(c/'RECEIPT.json');contexts[k]=q
 need(q['context']==k and q['status']=='PASS_FRESH_SOURCE_ONLY_CONTEXT_EXACT_TYPES_STD3' and q['application_object_inputs'] is False,k)
 need(q['source_modules']==reference['source_modules']==len(q['records']) and reference['roots']==len(q['roots']),'population')
 need(sha(c/'Audit.log')==q['audit_sha256'],'audit')
 for r in q['roots']:
  need((k,r['name'])not in seen and set(r['axioms'])<={'propext','Quot.sound','Classical.choice'} and r['type_repr'],r['name'])
  seen.add((k,r['name']))
 modules=set()
 for r in q['records']:
  mod=r['module'];rel=Path(*mod.split('.'));need(mod not in modules and r['exit_code']==0,mod)
  modules.add(mod);total+=1
  need(sha(source/'contexts'/k/rel.with_suffix('.lean'))==r['source_sha256'],mod)
  need(sha(c/'objects'/rel.with_suffix('.olean'))==r['object_sha256'],mod)
  need(sha(c/'logs'/(mod+'.log'))==r['log_sha256'],mod)
  r.pop('command');r.pop('seconds')
need((len(contexts),len(seen),total)==(35,67,385)==(top['contexts'],top['roots'],top['source_modules']),'aggregate')
report=dict(receipt_sha256=sha(run/'RECEIPT.json'),header=top,contexts=contexts)
b=(json.dumps(report,sort_keys=True,separators=(',',':'))+'\n').encode()
if dest.exists():need(gzip.decompress(dest.read_bytes())==b,'digest')
else:
 with dest.open('xb')as f,gzip.GzipFile(filename='',mode='wb',mtime=0,fileobj=f)as g:g.write(b)
print(len(contexts),len(seen),total,hashlib.sha256(b).hexdigest())

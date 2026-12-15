"""Second-pass verification of original source hashes and chunk coverage, without executing generated code."""
from pathlib import Path
import json,hashlib,sys,collections,zipfile
def need(x,msg):
 if not x:raise ValueError(msg)
def digest(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def check(repo,output):
 p=repo/'Solutions/ScopedWinnerSourcePV.v1/KERNEL_PLANE_SOURCE_ONLY_V6_FINAL.zip'
 need(digest(p)=='9908ab447063820bf0117ce18f78b85f67e6f22b08fdfa0249f6cab04b863e26','source capsule')
 with zipfile.ZipFile(p)as z:l=json.loads(z.read('kernel-plane-capsule-v6/SOURCE_LOCK.json'))
 runs=output/'words';proof=output/'checks'
 t=json.loads((runs/'RECEIPT.json').read_text());v=json.loads((proof/'RECEIPT.json').read_text())
 r={q['name']:q['receipt_sha256']for q in t['records']}
 need(len(r)==len(t['records'])==len(l['proposal_sources'])==10,'programs')
 for prog in l['proposal_sources']:
  sub=runs/prog['name'];rp=sub/'RECEIPT.json';data=json.loads(rp.read_text())
  need(digest(rp)==r[prog['name']] and data['source_sha256']==prog['source_sha256'],'producer')
  need(digest(sub/'run.stdout')==prog['trace_sha256']==data['trace_sha256'],'trace')
  need(len(data['steps'])==2 and all(y['exit']==0 for y in data['steps']),'execution')
 refs={z['module']:z for z in l['generated_chunks']};sizes=collections.Counter();seen=set()
 need(len(refs)==len(l['generated_chunks'])==len(v['records'])==3840,'count')
 for line in v['records']:
  row=dict(line);file=row.pop('path');m=row['module']
  need(m not in seen and row==refs[m]and file=='source/'+m.replace('.','/')+'.lean','record')
  seen.add(m)
  need(digest(proof/file)==refs[m]['source_sha256'],'source')
 for row in sorted(refs.values(),key=lambda x:(x['name'],x['first'])):
  a=row['name'];need(row['first']==sizes[a]and row['last']==row['first']+31,'nonconsecutive');sizes[a]+=32
 need(set(sizes)==set(r) and sum(sizes.values())==122880,'cells')
 print(json.dumps(dict(programs=10,module_source_matches=3840,cells=dict(sizes),trace_receipt=digest(runs/'RECEIPT.json'),chunk_receipt=digest(proof/'RECEIPT.json'),scope='Source regeneration and exact bytes. Generated Lean proof checks are separate.'),sort_keys=True))
if __name__=='__main__':check(*map(Path,sys.argv[1:]))

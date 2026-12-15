"""Extract a portable input-only capsule for regeneration of scoped numerical proof modules. No original receipts are restated."""
import zipfile,json,hashlib,sys
from pathlib import Path
def need(v,k):
 if not v:raise ValueError(k)
def sha(b):return hashlib.sha256(b).hexdigest()
def build(n,d):
 p=n/'Solutions/ScopedWinnerSourcePV.v1/KERNEL_PLANE_SOURCE_ONLY_V6_FINAL.zip'
 need(sha(p.read_bytes())=='9908ab447063820bf0117ce18f78b85f67e6f22b08fdfa0249f6cab04b863e26','container')
 d.mkdir(exist_ok=False);z=zipfile.ZipFile(p)
 def read(k):return z.read('kernel-plane-capsule-v6/'+k)
 old=json.loads(read('SOURCE_LOCK.json'))
 lock={k:old[k] for k in ('generated_chunks','proposal_sources')}
 need(len(lock['generated_chunks'])==3840 and len(lock['proposal_sources'])==10,'scope')
 lock.update(original_lock_digest=sha(read('SOURCE_LOCK.json')),container_digest=sha(p.read_bytes()),scope='Input subset. Generated modules need separate Lean proofs. The data producer is untrusted.')
 lines=[]
 def add(k,b):
  need(not Path(k).is_absolute()and'..'not in Path(k).parts,k)
  file=d/k;file.parent.mkdir(exist_ok=True,parents=True);file.write_bytes(b)
  lines.append(dict(path=k,bytes=len(b),sha256=sha(b)))
 for name in ('chunk_source.py','common.py','generate_chunks.py','generate_data.py','inputs/ALL50_INPUT_SERIALIZATION_V1.json'):
  add(name,read(name))
 for r in lock['proposal_sources']:
  b=read(r['path']);need(sha(b)==r['source_sha256'],'original source');add(r['path'],b)
 add('SOURCE_LOCK.json',(json.dumps(lock,sort_keys=True)+'\n').encode())
 add('environment.json',b'{"compiler":"/generic/lean/bin/lean"}\n')
 (d/'HASHES.json').write_text(json.dumps(dict(files=lines,scope='Regeneration inputs only'),sort_keys=True,indent=2)+'\n')
 print(sha(p.read_bytes()),len(lines))
if __name__=='__main__':build(*map(Path,sys.argv[1:]))

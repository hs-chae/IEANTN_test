"""Second verification of the full 4373-source untrusted generation, including all dependency names."""
from pathlib import Path
import sys,hashlib,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prove import header
def need(x,m):
 if not x:raise ValueError(m)
def digest(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def main(science,work):
 p=next(science.rglob('NUMERICAL_SOURCE_REGENERATION_OMISSIONS.json'))
 need(digest(p)=='09618afe3119f1b42b644f04ceb9daff8556b496ad689319036b902be4baded1','original omissions')
 m=json.loads(p.read_text());words=work/'generated533'
 v=json.loads((words/'RECEIPT.json').read_bytes())
 need(v['status']=='PASS_FRESH_DATA_REGENERATES_EXACT533_WORD_PROOF_SOURCES' and v['new_Lean_compile']is False and v['source_first_PV']is False and v['proof_objects_read']==[],'status')
 csv=work/'run56.csv';need(digest(csv)==v['native56_sha256']and len(csv.read_bytes().splitlines())==56,'run')
 files={z['module']:z['sha256'] for z in v['source_hashes']};need(len(files)==533,'coverage')
 seen=set();imports=0
 for z in m['sources']:
  k=z['module'];need(k not in seen,k);seen.add(k)
  if k in files:need(files[k]==z['sha256'],k);base=words/'lean'
  else:need(k.startswith('ScopedNumerical.GridChunks.'),k);base=work/'checks/source'
  f=base/(k.replace('.','/')+'.lean')
  need(digest(f)==z['sha256'] and f.stat().st_size==z['bytes'],k)
  need(set(header(f.read_text()))==set(z['imports']),k);imports+=len(z['imports'])
 need(len(seen)==4373 and set(files)<=seen,'coverage')
 print(json.dumps(dict(generated_files=len(seen),grid=3840,word_files=533,imports=imports,native_rows=56,native_csv=digest(csv),execution_receipt=digest(words/'RECEIPT.json'),qualification='Exact untrusted source and import identities. No general compiler, Lean proof or PV claim.'),sort_keys=True))
if __name__=='__main__':main(*map(Path,sys.argv[1:]))

"""Regenerate all study views and paper identities from a clean IEANTN_test checkout."""
import hashlib,json,stat,sys,subprocess as sp,os
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def digest(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def tree(path):
 h=hashlib.sha256()
 for p in sorted(path.rglob('*')):
  st=p.lstat()
  if stat.S_ISDIR(st.st_mode):continue
  if not stat.S_ISREG(st.st_mode) or st.st_nlink!=1:raise ValueError(p)
  h.update(json.dumps([p.relative_to(path).as_posix(),st.st_mode&511,st.st_size,digest(p)],ensure_ascii=True).encode()+b'\n')
 return h.hexdigest()
def main(repo,official,target,*pdf):
 meta=json.loads((root/'freeze.json').read_bytes())
 r=repo/'EXPOSURE_BUILD_RECEIPTS';s=r/'frozen';old=r/'supplement/astra63-rh'
 target.mkdir(exist_ok=False);base=target/'network';base.mkdir()
 def run(*a):sp.run([sys.executable,'-IB','-OO',*a],check=True)
 run(s/'reconstruct.py',repo,s,base/'full')
 for f,h in json.loads((old/'inputs/owner-choice.json').read_bytes())['extension'].items():
  if digest(repo/f)!=h:raise ValueError(f)
  dst=base/'full'/f
  with dst.open('xb')as o:o.write((repo/f).read_bytes())
  dst.chmod(0o664)
 import shutil
 facts=json.loads((root/'receipts/inputs.json').read_bytes())
 if tree(base/'full')!=facts['approved']:raise ValueError('extension')
 upstream=base/'full/upstream';upstream.mkdir()
 if sp.check_output(['git','-C',official,'rev-parse','HEAD'],text=True).strip()!=facts['upstream'].split()[0]:raise ValueError('version')
 for b in sp.check_output(['git','-C',official,'ls-files','-z']).split(b'\0'):
  if not b:continue
  k=Path(b.decode());f=upstream/k
  if not f.resolve().is_relative_to(upstream)or (official/k).is_symlink():raise ValueError(k)
  f.parent.mkdir(parents=True,exist_ok=True)
  shutil.copyfile(official/k,f);f.chmod(0o664)
 f=base/'full/EDITIONS.md';shutil.copyfile(root/'repro/EDITIONS.md',f);f.chmod(0o664)
 run('-c',"import runpy,sys,pathlib;sys.argv=sys.argv[1:];sys.path.insert(0,str(pathlib.Path(sys.argv[0]).parent));runpy.run_path(sys.argv[0],run_name='__main__')",root/'tools/extend.py',Path(os.environ['GOLDBACH']),Path(os.environ['LCM_CAPSULES']),base/'full')
 if tree(base/'full')!=meta['full']:raise ValueError('export')
 print('Full view digest matches',flush=True)
 run(r/'corpus.py',old/'catalogue.json',target/'papers',*pdf)
 cat=target/'papers/catalogue.json'
 given=(old/'catalogue.json').read_bytes()
 expected=json.loads(given)
 expected['files'].sort(key=lambda r:r['name'])
 if json.loads(cat.read_bytes())!=expected:raise ValueError('changed references')
 cat.write_bytes(given)
 for p in (target/'papers').iterdir():p.chmod(0o664)
 import shutil
 shutil.copytree(root/'design/input',target/'papers/input')
 import gzip,base64
 d=target
 (d/'corpus').mkdir();(d/'compute').mkdir()
 (d/'papers').rename(d/'corpus/common');base.rename(d/'compute/network')
 for f in ['tools','design','review','control','receipts']:shutil.copytree(root/f,d/f)
 for f in ['scratch/original','scratch/fetched','scratch/viz','compute/work','compute/papers','control/model','records']:(d/f).mkdir(parents=True,exist_ok=True)
 for name,b in json.loads(gzip.decompress((root/'repro/original.json.gz').read_bytes())).items():
  if Path(name).name!=name:raise ValueError(name)
  (d/'scratch/original'/name).write_bytes(base64.b64decode(b,validate=True))
 for f in json.loads((root/'receipts/fetched.json').read_text()):
  fp=next((p/f['name']for p in pdf if (p/f['name']).exists()),None)
  if not fp or digest(fp)!=f['sha256']:raise ValueError(f['name'])
  shutil.copy2(fp,d/'scratch/fetched'/fp.name)
  import fitz
  with fitz.open(fp)as book:(d/'scratch/fetched'/fp.with_suffix('.txt').name).write_text('\n'.join(t.get_text()for t in book))
 v=Path(os.environ['VIS_PACKAGE']).resolve()
 if json.loads((v/'package.json').read_bytes())['version']!='3.17.0':raise ValueError('viz version')
 shutil.copytree(v,d/'scratch/viz/node_modules/@viz-js/viz')
 for name in ['tokenizer.json','model_quantized.onnx','revision.json']:
  f=d/'control/model'/name;shutil.copy2(Path(os.environ['MODEL_DIR'])/name,f)
  if digest(f)!=meta['files']['control/model/'+name]:raise ValueError('model')
 env=dict(os.environ,OPENBLAS_NUM_THREADS='1',TOKENIZERS_PARALLELISM='false')
 for args in [['blueprint.py'],['collect.py'],['semantic.py','index']]:
  sp.run([sys.executable,'-IB','tools/'+args[0],*args[1:]],cwd=d,env=env,check=True)
 for f in (d/'corpus/common').rglob('*'):
  if f.is_file():f.chmod(0o664)
 if tree(d/'corpus/common')!=meta['papers']:raise ValueError('paper collection')
 print('Papers and transcripts match')
if __name__=='__main__':main(*(Path(p).resolve()for p in sys.argv[1:]))

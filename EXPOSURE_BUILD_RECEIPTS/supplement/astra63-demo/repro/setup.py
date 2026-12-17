"""Populate a private offline replay root. Does not dispatch research."""
import json,shutil,subprocess as sp,hashlib,sys,os
from pathlib import Path
bundle=Path(__file__).resolve().parents[1]
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def need(x,s):
 if not x:raise ValueError(s)
def main(repo,binary,work,*papers):
 pins=json.loads((bundle/'freeze.json').read_bytes())
 need(not work.exists(),'use fresh directory')
 work.mkdir(mode=0o700)
 src=bundle/'harness';shutil.copytree(src,work,dirs_exist_ok=True)
 for x in ['scratch','private','records','receipts','corpus','compute/work','compute/papers','control/model']:
  (work/x).mkdir(exist_ok=False,parents=True)
 for x in ['design','port','repro','proofs']:shutil.copytree(bundle/x,work/'public'/x)
 shutil.copytree(bundle/'design',work/'design')
 shutil.copyfile(bundle/'freeze.json',work/'public/freeze.json')
 sp.run([sys.executable,'-IB',bundle/'repro/materialize.py',repo,work/'views',*papers],check=True)
 (work/'views/network').rename(work/'compute/network')
 (work/'views/papers').rename(work/'corpus/common')
 shutil.copy2(binary,work/'tools/bwrap')
 for f,digest in pins['frozen_files'].items():
  if f.startswith('control/model/')or f=='tools/freeze.py':continue
  need(sha(work/f)==digest,'source or bwrap drift '+f)
 # No project packages in the mounted image
 generic=work/'compute/generic'
 (work/'generic.jsonl.gz').rename(work/'compute/generic.jsonl.gz')
 if os.getenv('PINNED_IMAGE'):
  shutil.copytree(Path(os.environ['PINNED_IMAGE']).resolve(),generic,symlinks=True)
  result=sp.check_output([sys.executable,'-IB',work/'tools/rehash.py'],cwd=work,text=True)
  need(result.split()==['133380',pins['generic']],'image')
 else:
  prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=repo,text=True).strip())
  need('6a10ac8c22beadecabdbb0919c2b50214762f91d' in sp.check_output([prefix/'bin/lean','--version'],text=True),'compiler')
  shutil.copytree(prefix,generic/'lean',symlinks=True)
  pins={v['name']:v['rev']for v in json.loads((src/'lake-manifest.json').read_bytes())['packages']}
  for name in ('mathlib','batteries','aesop','plausible','proofwidgets','LeanSearchClient','importGraph','Qq'):
   pkg=repo/'.lake/packages'/name
   need(sp.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()==pins[name],name)
   shutil.copytree(pkg/'.lake/build/lib/lean',generic/name,symlinks=True)
 sp.run(['/usr/bin/python3','-I',work/'tools/isolated_compute.py','--self-test'],cwd=work,check=True)
 print('Offline staging completed. A new build may differ in modes and cache bytes. See README for exact-image requirements for new sessions.')
if __name__=='__main__':main(*(Path(a).resolve() for a in sys.argv[1:]))

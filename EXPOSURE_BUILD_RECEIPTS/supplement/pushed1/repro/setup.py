"""Build isolated replay workspace without a research dispatch."""
from pathlib import Path
import sys,shutil,hashlib,subprocess as sp,json,os
src=Path(__file__).resolve().parents[1]
def sha(p):
 with p.open('rb') as s:return hashlib.file_digest(s,'sha256').hexdigest()
def need(ok,msg):
 if not ok:raise ValueError(msg)
def run(repo,work,binary,*papers):
 work.mkdir(mode=0o700)
 pins=json.loads((src/'freeze.json').read_bytes())
 for name in ['tools','design','control','review']:shutil.copytree(src/name,work/name)
 for name in ['private','records','scratch','compute/work','compute/papers','receipts','corpus','public','control/model']:(work/name).mkdir(parents=True)
 shutil.copy2(src/'freeze.json',work/'public/freeze.json')
 shutil.copy2(src/'repro/revision.json',work/'control/model/revision.json')
 def go(*cmd):sp.run(cmd,cwd=work,check=True)
 need(sha(binary)==pins['files']['tools/bwrap'],'launcher identity')
 shutil.copy2(binary,work/'tools/bwrap')
 go('git','clone','-q','--no-hardlinks',repo,work/'publication')
 go('git','-C','publication','checkout','-q','--detach',(src/'control/pin').read_text().strip())
 go(sys.executable,'-IB',src/'repro/materialize.py',work/'publication',work/'views',*papers)
 (work/'views/papers').rename(work/'corpus/common')
 (work/'views/network').rename(work/'compute/network')
 go(sys.executable,'-IB',work/'tools/prints.py')
 for k,h in pins['files'].items():
  if k.startswith(('design/','tools/')):need(sha(work/k)==h,k)
 img=work/'compute/generic'
 prev=work/'publication/EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo/harness'
 shutil.copy2(prev/'generic.jsonl.gz',work/'compute/generic.jsonl.gz')
 if os.getenv('PINNED_IMAGE'):
  shutil.copytree(Path(os.environ['PINNED_IMAGE']).resolve(),img,symlinks=True)
  got=sp.check_output([sys.executable,'-IB','tools/rehash.py'],cwd=work,text=True)
  need(got.strip()==pins['generic'],'generic image')
 else:
  prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=repo,text=True).strip())
  need('6a10ac8c22beadecabdbb0919c2b50214762f91d' in sp.check_output([prefix/'bin/lean','--version'],text=True),'compiler')
  shutil.copytree(prefix,img/'lean',symlinks=True)
  versions={v['name']:v['rev'] for v in json.loads((prev/'lake-manifest.json').read_bytes())['packages']}
  for name in ['mathlib','batteries','aesop','plausible','proofwidgets','LeanSearchClient','importGraph','Qq']:
   pkg=repo/'.lake/packages'/name
   need(sp.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()==versions[name],name)
   shutil.copytree(pkg/'.lake/build/lib/lean',img/name,symlinks=True)
 go('/usr/bin/python3','-I','tools/isolated_compute.py','--self-test')
 print('Read README for offline replay. New builds may differ in cache bytes.')
if __name__=='__main__':run(*(Path(x).resolve()for x in sys.argv[1:]))

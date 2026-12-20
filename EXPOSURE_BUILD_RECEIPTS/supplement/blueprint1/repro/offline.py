"""Build the mathematical core in an isolated empty work tree, without starting a model."""
from pathlib import Path
import json,subprocess as sp,sys,os,shutil,hashlib
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
from materialize import tree
def run(repo,d,bwrap,rg):
 cfg=load(base/'freeze.json')
 need(tree(d/'compute/network/full')==cfg['full']and tree(d/'corpus/common')==cfg['papers'],'staged sources')
 def h(p):return hashlib.sha256(p.read_bytes()).hexdigest()
 for f in [bwrap,rg]:
  name='tools/'+f.name
  need(name in ['tools/bwrap','tools/rg']and h(f)==cfg['files'][name],'tool')
  shutil.copy2(f,d/name)
 for name,sha in cfg['files'].items():
  if name.startswith('tools/'):need(h(d/name)==sha,name)
 prev=repo/'EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo/harness'
 img=d/'compute/generic'
 shutil.copy2(prev/'generic.jsonl.gz',d/'compute/generic.jsonl.gz')
 if os.getenv('PINNED_IMAGE'):
  shutil.copytree(Path(os.environ['PINNED_IMAGE']).resolve(),img,symlinks=True)
  r=sp.check_output([sys.executable,'-IB','tools/rehash.py'],cwd=d,text=True)
  need(r.strip()==cfg['generic'],'image digest')
 else:
  prefix=Path(sp.check_output(['lean','--print-prefix'],cwd=repo,text=True).strip())
  need('6a10ac8c22beadecabdbb0919c2b50214762f91d' in sp.check_output([prefix/'bin/lean','--version'],text=True),'compiler')
  shutil.copytree(prefix,img/'lean',symlinks=True)
  versions=load(base/'receipts/inputs.json')['packages']
  for name in ['mathlib','batteries','aesop','plausible','proofwidgets','LeanSearchClient','importGraph','Qq']:
   pkg=repo/'.lake/packages'/name
   need(sp.check_output(['git','-C',pkg,'rev-parse','HEAD'],text=True).strip()==versions[name],name)
   shutil.copytree(pkg/'.lake/build/lib/lean',img/name,symlinks=True)
  print('Package source revisions checked. Cache bytes may differ.')
 def go(*args):return sp.check_output(['/usr/bin/python3','-I','tools/isolated_compute.py',*args],cwd=d)
 check=decode(go('--self-test'))
 need(check['passed']is True and len(check['checks'])==41 and all(check['checks'].values()),'isolation')
 w=d/'compute/work/build';w.mkdir()
 shutil.copy2(d/'tools/core.py',w)
 raw=go('--work',w,'--network-input',d/'compute/network/full','--timeout','3600','--','python3','-IB','core.py')
 expected={row[0]:row[1] for row in map(decode,(base/'receipts/built.jsonl').read_bytes().splitlines())}
 got={row[0]:row[1] for row in map(decode,raw.splitlines())}
 need(expected==got and len(got)==378,'source inventory')
 (d/'records/rebuilt.jsonl').write_bytes(raw)
 print('All 378 source modules compiled in an offline view')
if __name__=='__main__':run(*(Path(a).resolve() for a in sys.argv[1:]))

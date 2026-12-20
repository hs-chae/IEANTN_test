"""Disposable negative tests. Run at all CPython optimization levels. No code from the archive is evaluated."""
import tempfile,subprocess as sp,shutil,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
from concurrent.futures import ThreadPoolExecutor
def go(root,cmd,flag,ok):
 args=[sys.executable,'-IB']+([flag] if flag else [])+[str(root/'repro'/(cmd+'.py'))]
 p=sp.run(args,cwd=root,capture_output=True)
 need((p.returncode==0)==ok,cmd+str((flag,p.returncode,p.stderr[-160:])))
def test():
 with tempfile.TemporaryDirectory()as d:
  world=Path(d)/'copy';shutil.copytree(base,world)
  def run(cmd,ok):
   with ThreadPoolExecutor(3)as w:list(w.map(lambda f:go(world,cmd,f,ok),['','-O','-OO']))
  cases=[
   ('score','adjudication.json',lambda v:v.pop('a021eedb')),
   ('score','adjudication.json',lambda v:v['a021eedb']['rows'][2]['values'].__setitem__(0,'1/0')),
   ('score','adjudication.json',lambda v:v['119d5abc']['rows'][1]['values'].__setitem__(3,'1.01')),
   ('score','adjudication.json',lambda v:v['6298bb7b']['rows'][3]['values'].__setitem__(1,True)),
   ('score','reviews.json.gz',lambda v:v['6298bb7b'].pop('N')),
   ('verify','runs.json.gz',lambda v:next(iter(v['trials'].values()))['checks'].__setitem__('exact_model',False)),
   ('verify','sources.json.gz',lambda v:v['objects'].pop(next(iter(v['objects'])))),
   ('contrast','mapping.json',lambda v:v.__setitem__('U1-NL',v['U1-full'])),
   ('sensitivity','alternative.json',lambda v:v['6298bb7b'][0]['values'].__setitem__(2,'NaN')),
   ('reproduce','supplement.json',lambda v:v.pop('6ca7cb7e')),
   ('trace','uses.json',lambda v:next(iter(v.values())).__setitem__('network/',-1)),
   ('remote_check','scores.json',lambda v:v.pop('bb244da6')),
   ('pathcheck','pathways.json',lambda v:v.pop('e46644a1')),
   ('meter','cost.json',lambda v:v['byAgent'].pop(next(iter(v['byAgent']))))]
  for cmd in sorted(set(k for k,n,f in cases)):run(cmd,True)
  for cmd,n,f in cases:
   p=world/'study'/n;s=p.read_bytes()
   v=load(p);f(v);save(p,v);run(cmd,False);p.write_bytes(s)
  for raw in [b'{"u":1,"u":2}',b'{"u":NaN}']:
   p=world/'study/adjudication.json';s=p.read_bytes();p.write_bytes(raw);run('score',False);p.write_bytes(s)
  print('16 mutations rejected in all three optimization modes')
if __name__=='__main__':test()

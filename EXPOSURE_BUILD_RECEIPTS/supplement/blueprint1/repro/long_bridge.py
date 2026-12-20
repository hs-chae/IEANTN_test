"""Reconstruct the two omitted intermediate witness streams in separate offline workspaces.
Only the loop stop is specialized to the manuscript join. All outputs require fresh validation.
"""
from pathlib import Path
import concurrent.futures,subprocess as sp,secrets,time,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
def run():
 root=Path(sys.argv[1]).resolve(strict=True)
 cfg=load(base/'freeze.json');launcher=root/'tools/isolated_compute.py'
 need(digest(launcher.read_bytes())==cfg['files']['tools/isolated_compute.py'],'launcher')
 z=load(study/'sources.json.gz')
 k,=[s for s in z['dirs']if digest(('blue-anon-v1-'+s).encode())[:6]=='c8f10d']
 files=z['dirs'][k][-1]
 def lane(arg):
  file,end=arg
  w=root/'compute/work'/('lcm-'+secrets.token_hex(12));w.mkdir()
  for name,h in files.items():
   if re.fullmatch('[a-zA-Z0-9_]+[.]py',name):
    b=z['objects'][h].encode();need(digest(b)==h,'source')
    if name==file:
     need(b.count(b'while n<N:')==1,'loop')
     b=b.replace(b'while n<N:',f'while n<{end}:'.encode())
    (w/name).write_bytes(b)
  start=time.monotonic()
  p=sp.run(['/usr/bin/python3','-I',launcher,'--work',w,'--timeout','1500','--','/usr/bin/python3','-B',file],cwd=root,capture_output=True,timeout=1550)
  print(file,w,p.returncode,round(time.monotonic()-start,3),digest(p.stdout),digest(p.stderr),flush=True)
  need(p.returncode==0 and (w/'data').is_file() and not (w/'data').is_symlink(),'generation')
  return (w/'data').read_bytes()
 if len(sys.argv)==5 and sys.argv[2]=='--resume':
  blocks=[]
  for arg in sys.argv[3:]:
   need(re.fullmatch(r'lcm-[0-9a-f]{24}',arg),'job identifier')
   f=root/'compute/work'/arg/'data'
   need(f.resolve()==f and f.is_file(),'regular stream')
   blocks.append(f.read_bytes())
  data=b''.join(blocks)
  need(digest(data)==load(study/'lcm-check.json')['streamSHA256'],'streams')
 else:
  with concurrent.futures.ThreadPoolExecutor(2)as ex:
   data=b''.join(ex.map(lane,[('bridge.py',12823561),('continue.py',530334841)]))
 from lcm_check import examine
 result=examine(data,z['objects'][files['checked']])
 out=json.dumps(result,sort_keys=True,indent=1)
 if len(sys.argv)==3 and sys.argv[2]=='--show':print(out)
 else:
  need(out+'\n'==(study/'lcm-check.json').read_text(),'table comparison')
  print('Identical witness streams, checked all prime powers and endpoints.')
if __name__=='__main__':run()

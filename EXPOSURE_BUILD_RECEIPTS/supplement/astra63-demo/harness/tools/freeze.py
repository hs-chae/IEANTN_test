from match import *
import gzip
sys.path.insert(0,str(ROOT/'design'))
from schedule import queue,task
def require_controls():
 x=read(ROOT/'receipts/isolation_preflight.json');require(x['passed'] and len(x['checks'])==41 and all(x['checks'].values()),'offline')
 inputs={p.name:hashdir(p)for p in (ROOT/'compute/network').iterdir() if p.is_dir() and p.name in ['flat','formal','full','prose','noL','noR']}
 old=read(ROOT.joinpath('publication/EXPOSURE_BUILD_RECEIPTS/supplement/astra63-four/manifest.json'))
 require(inputs['full']==old['export'] and hashdir(ROOT/'corpus/common')==old['papers'],'inherited resources')
 for a in ['NL','prose','formal','full']:
  r=read(ROOT/'private'/('check'+a)/'receipt.json')
  require(r['status']=='PASS_SEALED_ROUTING_ONLY' and len(r['checks'])>=20 and all(r['checks'].values()) and r['arm']==a and r['export']==inputs.get(a,inputs['full']) and r['papers']==old['papers'] and r['controller_sha256']==hashfile(ROOT/'tools/runtime.py'),'routing')
 tools={f.relative_to(ROOT).as_posix():hashfile(f)for d in ['tools','design','control/model']for f in sorted((ROOT/d).rglob('*'))if f.is_file() and '__pycache__' not in f.parts}
 require(list(queue())==read(ROOT/'design/order.json'),'schedule')
 return dict(inputs=inputs,papers=old['papers'],generic=old['generic'],frozen_files=tools,cli=sp.check_output(['codex','--version'],text=True).strip(),model='gpt-6.3-astra',effort='high',tasks={key:sha(task(key).encode()) for phase in queue() for block in phase for key in block},prior='b1d307ed1f021624a13c61225c46f60252bc5ea2')
if __name__=='__main__':
 require(not (ROOT/'private/runs').exists(),'cannot overwrite')
 c=require_controls()
 require(len(c['tasks'])==88,'keys')
 print('checked constants, treatment controls and order',flush=True)
 image=sp.check_output([sys.executable,"-IB",ROOT/"tools/rehash.py"],cwd=ROOT,text=True).split()
 require(image==["133380",c["generic"]],"generic")
 save(ROOT/'public/freeze.json',c)
 print(hashfile(ROOT/'public/freeze.json'))

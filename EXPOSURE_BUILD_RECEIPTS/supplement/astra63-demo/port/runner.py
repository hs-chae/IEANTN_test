"""Run inside the independent study directory on the trusted host."""
from pathlib import Path
import sys,time,concurrent.futures,subprocess
here=Path(__file__).resolve().parent
root=here.parents[1]
sys.path[:0]=[str(root/'tools'),str(here)]
import experiment as e
from order import plan
def main():
 cfg=e.lock()
 pin=(root/'control/port').read_text().strip()
 for name in ['Goal.txt','PROTOCOL.md','runner.py','challenge.txt','order.py','plan.json']:
  src=subprocess.check_output(['git','-C',root/'publication','show',pin+':EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo/port/'+name])
  e.require(src==(here/name).read_bytes(),'port pin')
 while not (root/'records/research-done.json').exists():time.sleep(12)
 tasks,order=plan()
 manifest=e.read(here/'plan.json')
 e.require(manifest==dict(tasks={k:e.sha(v.encode())for k,v in tasks.items()},order=order),'plan')
 cfg['tasks']=manifest['tasks']
 e.task=lambda k:tasks[k]
 e.R=root/'private/ports'
 e.R.mkdir()
 for phase in order:
  with concurrent.futures.ThreadPoolExecutor(2)as ex:
   list(ex.map(lambda z:e.block(z[1],6*z[0],cfg),enumerate(phase)))
 e.save(root/'records/port-done.json',dict(at=e.utc()))
if __name__=='__main__':main()

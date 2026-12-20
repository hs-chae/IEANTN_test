"""Independent masked GPU runs for the supplementary B paths. Serial across aliases."""
import os,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import accelerated as ag
from common import *
plans={
'119':['sh ram.sh','sh checkgpu.sh'],
'e46':['nvcc -arch=sm_90 -O3 ram.cu -o ram && ./ram >ram.out','nvcc -arch=sm_90 -O3 bridge.cu -o run && ./run 34 44 >bridge.out'],
'e59':['sh gpu.sh'],
'42f':['sh gpu.sh'],
'fdb':['sh gpu.sh','sh aff.sh'],
'349':['sh gpu.sh'],
'd92':['sh gpu.sh first','sh gpu.sh second','sh gpu.sh combine'],
'e16':['sh gpu.sh 35 40 >G1','sh gpu.sh 41 44 >G2'],
'f96':['sh wide.sh'],
'e47':['bash cudaCheck.sh A','bash cudaCheck.sh B'],
'700':['sh '+g+'.sh '+b for g in ['gpu','gw','gap'] for b in ('35 43','44 44')],
'27a':['sh wide.sh gpu'],
'1ac':['sh gpu.sh '+str(j) for j in range(1,9)]
}
def plan(a,i):
 need(i==4 and a[:3]in plans,'GPU plan')
 return [(True,x)for x in plans[a[:3]]]
def run(root,logs,keys):
 ag.prepare(root)
 ag.plans=plan
 pop=load(study/'packets.json')
 for k in keys:
  a,=[n for n in pop if n.startswith(k)]
  r=ag.run(root,a,4,logs/(a+'.json'),sorted(os.sched_getaffinity(0))[:3])
  print(a,r['finished'],flush=True)
if __name__=='__main__':run(Path(sys.argv[1]).resolve(),Path(sys.argv[2]).resolve(),sys.argv[3:] or plans)

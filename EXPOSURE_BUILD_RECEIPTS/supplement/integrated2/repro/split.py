"""Retain first-launch timeout receipts. Only split independent shell invocations, on fresh work."""
import os,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import accelerated as acc
from common import *
plans={
 'f96':["set -eo pipefail; sed -n '1,6p' wide.sh | sh -eu","sed -n '7p' wide.sh | sh -eu","sed -n '8p' wide.sh | sh -eu","sed -n '9,$p' wide.sh | sh -eu"],
 'e47':['bash cudaCheck.sh A','set -eu; nvcc -O3 -arch=sm_90 turbo.cu -o turbo; ./turbo 43 0 1 > partB','./turbo 44 0 1 >> partB','set -eu; ./turbo 45 0 1 >> partB; /usr/bin/python3 bins.py B']
}
def plan(a,i):
 need(i==4,'C4')
 return [(True,x)for x in plans[a[:3]]]
if __name__=='__main__':
 root=Path(sys.argv[1]).resolve()
 acc.prepare(root);acc.plans=plan
 for k in sys.argv[3:]:
  a,=[n for n in load(study/'packets.json')if n.startswith(k)]
  need(acc.run(root,a,4,Path(sys.argv[2]).resolve()/(a+'.json'),sorted(os.sched_getaffinity(0))[:3])['finished'],'split '+a)

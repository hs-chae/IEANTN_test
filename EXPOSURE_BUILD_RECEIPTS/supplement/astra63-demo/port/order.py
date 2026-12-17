from pathlib import Path
import json,hashlib
here=Path(__file__).resolve().parent
def sha(x):return hashlib.sha256(x.encode()).hexdigest()
def plan():
 tasks={};order=[]
 for rep in ['d','e']:
  phase=[]
  for rg in ['U','R']:
   group=[]
   for a in ['formal','noL','flat','full','NL','prose']:
    k='L3-'+rg+'-'+rep+'-'+a;group.append(k)
    policy='Only unconditional mathematics. No RH, QRH or conditional consequences.' if rg=='U' else 'Full RH is available as mathematical background. The requested theorem must still have the exact hypothesis list shown. Distinguish where RH enters, if anywhere.'
    access={'NL':'No supplementary library.', 'prose':'Optional mathematical exposition in /network/GUIDE.md.'}.get(a,'Optional library of formal mathematical statements and solutions under /network with GUIDE.md.')
    if a=='full':access+=' It includes verified programs and source-level verification infrastructure.'
    tasks[k]=(here/'challenge.txt').read_text().replace('GOAL',(here/'Goal.txt').read_text()).replace('REGIME',policy).replace('ACCESS',access)
   phase.append(sorted(group,key=lambda k:sha('StabilityTransfer/20261216/'+k)))
  order.append(phase)
 return tasks,order
if __name__=='__main__':
 t,q=plan();print(json.dumps(dict(tasks={k:sha(s)for k,s in t.items()},order=q),indent=1))

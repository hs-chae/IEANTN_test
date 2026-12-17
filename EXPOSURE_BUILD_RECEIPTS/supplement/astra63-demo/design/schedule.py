from pathlib import Path
from hashlib import sha256
import json
here=Path(__file__).resolve().parent
regimes={'U':'Use only unconditional mathematics. No RH, QRH or conditional consequences, even through other statements. Published unconditional results and rigorously scoped finite computations are allowed.', 'R':'Full Riemann hypothesis for the Riemann zeta function is available, including any valid consequences. No other conjecture. Distinguish where RH enters and what survives unconditionally.'}
params={'L1':[7,9968,4],'L2':[9,11562,6],'P1':[3400,-166,406,550],'P2':[4096,112,129,950]}
def task(k):
 family,reg,rep,arm=k.split('-')
 sub=(here/(family[0]+'.txt')).read_text()
 for c,v in zip('KTB' if family[0]=='L' else 'AMND',params[family],strict=True):sub=sub.replace('@'+c,str(v))
 info={'NL':'There is no supplementary library.', 'prose':'Optional mathematical exposition in /network/GUIDE.md.'}.get(arm,'An optional library of mathematical statements, dependencies and proof materials is mounted at /network, with GUIDE.md. Check individual hypotheses and proof status.')
 if arm=='full':info+=' The library also contains computational programs and source-level verification infrastructure.'
 return (here/'task.txt').read_text().replace('SUBJECT',sub.strip()).replace('REGIME',regimes[reg]).replace('ACCESS',info)
seed='Exposure-mechanisms/20261216/crossover1'
def rank(z):return sha256((seed+z).encode()).hexdigest()
def queue():
 for rep in 'ab':
  blocks=[]
  for f in params:
   for r in regimes:
    blocks.append(sorted([f+'-'+r+'-'+rep+'-'+a for a in ['NL','prose','formal','full']],key=rank))
  yield sorted(blocks,key=lambda b:rank(''.join(b)))
 # Focal proof-withdrawal and navigation controls. Each includes an intact re-replication.
 for j in '12':
  yield sorted([sorted([f+j+'-'+r+'-c-'+a for a in ['formal','no'+('L' if f=='L' else 'R'),'flat']],key=rank) for f in 'LP' for r in regimes],key=lambda b:rank(''.join(b)))
if __name__=='__main__':
 print(json.dumps(list(queue()),indent=1))

from pathlib import Path
import sys,subprocess as sp,tempfile
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def run():
 ref=load(base/'math/extremes.json')['axes'];args=[];ids=[]
 for j in (20,22,24):
  for l in (4,11):
   for s in ['C','D']:
    key=str(j)+'-'+s+str(l);v=ref[key]
    n=int(F(v['inf_lo'])*10**12);need(int(F(v['inf_hi'])*10**12)==n,'round')
    args.extend([str(n),str(n+1)]);ids.append(key)
 with tempfile.TemporaryDirectory()as q:
  exe=Path(q)/'scan'
  sp.run(['g++','-std=c++17','-Wall','-Wextra','-O3','-fsanitize=undefined','-fno-sanitize-recover=undefined',base/'repro/predecessor.cpp','-o',exe],check=True)
  b=sp.check_output([exe],text=True,input=' '.join(args)+'\n')
 out={}
 for key,row in zip(ids,b.splitlines(),strict=True):
  j,l,w,e,m,n,x=map(int,row.split())
  need(key==str(j)+'-'+'CD'[w]+str(l)and 2**j<=x<2**(j+1) and 2**(j-1)*m<e<2**j*m,'range')
  need(F(ref[str(j)+'-C'+str(l)]['inf_lo'])*l*2**(j+1)/(j+1)**4>n,'later counts')
  out[key]=dict(start=str(F(e,m)),minPrimes=n,at=x)
 return out
if __name__=='__main__':
 z=run()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1))
 else:need(len(sys.argv)==1 and z==load(base/'math/predecessor.json'),'preceding bands');print('Earlier starts and prime-count minima verified')

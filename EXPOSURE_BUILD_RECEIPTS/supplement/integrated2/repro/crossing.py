from pathlib import Path
import sys,math,tempfile,subprocess
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
def lg(x):
 y=F(x)/2**35
 need(1<y<2,'range')
 def red(z):
  v=(z-1)/(z+1)
  return sum(2*v**j/j for j in range(1,107,2))
 a=35*red(F(2))+red(y)
 return a,a+36*F(18,8*107*3**107)
def compute():
 with tempfile.TemporaryDirectory()as tmp:
  exe=Path(tmp)/'run'
  subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-fsanitize=undefined','-fno-sanitize-recover=undefined','-o',exe,base/'repro/crossing.cpp'],check=True)
  rows=dict(tuple(map(int,s.split()))for s in subprocess.check_output([exe],text=True).splitlines())
 N=38358837682;M=14111427770
 need(rows=={N:1644673232,M:632207037},'sieve')
 e=sum(F(1,math.factorial(j)) for j in range(44));E=e+F(2,math.factorial(44))
 need(E*M<N and N+1<e*(M+1),'floor range')
 need((N+1)%2521==0,"integer endpoint")
 x=N+F('.217926365144657728');y=x+F('1e-18')
 a=rows[N]**2*lg(x)[0]-E*x*rows[M]
 b=rows[N]**2*lg(y)[1]-e*y*rows[M]
 need(a>0>b and e*rows[M]*N>rows[N]**2,'bracket')
 return dict(counts={str(n):v for n,v in rows.items()},floorAtN=int(N/E),left=str(x-N),right=str(y-N),leftGapTimes1e15=int(a*10**15),rightGapTimes1e15=int(b*10**15))
if __name__=='__main__':
 z=compute()
 if sys.argv[1:]==['--show']:print(json.dumps(z,indent=1))
 else:need(len(sys.argv)==1 and z==load(base/'math/crossing.json'),'crossing');print('Local Ramanujan crossing enclosed independently')

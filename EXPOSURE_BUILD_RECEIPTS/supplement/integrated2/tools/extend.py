from match import *
g,l,root=map(Path,sys.argv[1:])
require(hashdir(root)=='419a3196cb473ab99c38ea79c763d9c0e83f675ff59d4efd04e91805b516d88d','prior full')
dest=root/'Additional'
v='573836a6ee9f5f6966fea0839df0a06ca2a3ec0b'
def put(p,b,m=420):
 p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);p.chmod(m)
for x in sp.check_output(['git','-C',g,'ls-tree','-r',v]).decode().splitlines():
 a,n=x.split('\t');mode,kind,h=a.split()
 if n.split('/')[0] not in ('applications','source','tools','vendor','VerificationCore','GoldbachPV.lean','LICENSE','lake-manifest.json','lakefile.toml','lean-toolchain'):continue
 if any(t in n.split('/') for t in ['review','coordination','reports','reviewers']):continue
 if n.endswith(('.log','.patch','.diff','.html')):continue
 require(kind=='blob' and mode in ['100644','100755'],'file')
 b=(g/n).read_bytes()
 require(hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,n)
 put(dest/'Goldbach'/n,b,int(mode,8)&511)
for k,sub in [('Cover','primecover/source-only-v2'),('Witness','witness/source-only-final-v2/inputs')]:
 for f in sorted((l/sub).rglob('*')):
  if not f.is_file():continue
  n=str(f.relative_to(l/sub))
  if k=='Cover':
   if not (n.startswith(('lean/LCMSourcePV/','c/')) or n in ('lean/WitnessCGrammar.lean','lean/LucasCore.lean','lean/PartialFactor.lean','EXPECTED_OUTPUTS.json')):continue
   if n.endswith('/LcmConsumers.lean'):continue
  elif n.startswith('overlay/') or f.suffix not in ('.lean','.c','.h','.py','.json','.txt','.inc'):continue
  b=f.read_bytes()
  if any(t in b for t in (b'import E1',b'import ExposureEvolution',b'/ryu/',b'ivy-pushed-',b'ivy-blue-',b'exposure_test',b'IEANTN_Exposure')):continue
  put(dest/k/n,b)
put(dest/'README.md',b'''Local source supplements. Goldbach contains the count and direct C++/CUDA applications with models, tools and source, plus older segmented versions. They have distinct contracts. Cover contains the C prime constructors and fixed input proofs. Witness contains finite search and arithmetic sources. Original strong target proofs and experimental scoring materials are withheld. Some adapters consequently have missing imports. Use /network/tools/prove.py with explicit roots for Lean. All source is supplied for independent examination. A restricted syntax model requires checking its interpretation. A successful compile alone does not certify a numerical run. Do not quote local paths or reproduce library content in your anonymous manuscript. Identify the dependency and exact locations in Evidence.md.
''')
print(hashdir(dest),hashdir(root))

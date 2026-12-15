"""Use archived source layout with exactly the exported C++ and include bytes."""
from pathlib import Path
import hashlib,json,gzip,shutil,sys,subprocess as sp
def need(v,m):
 if not v:raise ValueError(m)
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def layout(inventory,out):
 lock={}
 for line in gzip.open(inventory):
  a,k,_,h=json.loads(line)
  if a.endswith('/ORIGINAL_SOURCE_FIRST_COMPLETE_20261116.tar.xz') and '/native-inputs-v1/sensitivity56/source/'in k:
   rel=k.split('/sensitivity56/source/')[1];need(rel not in lock,rel);lock[rel]=h
 need(len(lock)==730,'layout count')
 out.write_text(json.dumps(lock,sort_keys=True,indent=1)+'\n')
def run(mapping):
 source=Path('/network');work=Path('/work');base=work/'proposals56'
 by={};lock=json.loads(mapping.read_text());need(len(lock)==730,'source layout');base.mkdir(exist_ok=False)
 for p in sorted(source.rglob('*')):
  if p.is_file():by[digest(p)]=p
 for k,h in lock.items():
  path=base/k;need(path.resolve().is_relative_to(base)and h in by,k);path.parent.mkdir(exist_ok=True,parents=True)
  shutil.copyfile(by[h],path);need(digest(path)==h,k)
 binary=work/'execute56';csv=work/'run56.csv'
 args=['/generic/lean/bin/clang','-std=c++17','-O2','-I/generic/lean/include','-isystem','/usr/include/c++/11','-isystem','/usr/include/x86_64-linux-gnu/c++/11','-isystem','/usr/lib/gcc/x86_64-linux-gnu/11/include',str(base/'scoped_sensitivity_verified.cpp'),'-L/generic/lean/lib/lean','-lleanshared','-Wl,-rpath,/generic/lean/lib/lean','-o',str(binary)]
 sp.run(args,check=True)
 with csv.open('xb')as f:sp.run([binary],stdout=f,check=True)
 need(len(csv.read_text().splitlines())==56,'output')
 print(json.dumps(dict(compile=args,binary=digest(binary),csv=digest(csv),layout=digest(mapping))),flush=True)
 sp.run(['/usr/bin/python3','-B','-I','/network/Supporting/WordInputs/regenerate_word_sources.py','--chunks-root','/work/checks/source','--native56',str(csv),'--out','/work/generated533'],check=True)
if __name__=='__main__':
 if sys.argv[1]=='layout':layout(*map(Path,sys.argv[2:]))
 elif sys.argv[1]=='run':run(Path(sys.argv[2]))
 else:raise ValueError('mode')

"""Test whether the exact recorded manuscript proof can serve the common IEANTN consumer."""
from pathlib import Path
import sys,os,secrets,shutil,subprocess as sp,hashlib,json,concurrent.futures,re
sys.path.insert(0,str(Path(__file__).parent.resolve()))
from analyze import require,load,sha,base,parse
def compile_one(v):
 root=Path(sys.argv[1]).resolve()
 k=v.name
 require(re.fullmatch(r'P[12]-[UR]-[abc]-(NL|prose|formal|full|flat|noR)-[012]',k),'key')
 o=load(v/'origin.json');name=o['name']
 require(re.fullmatch(r'\w+\.lean',name),'source file')
 src=base/'study/artifacts'/k/name
 require(o['sha256']==sha(src.read_bytes()),'changed source')
 w=root/'compute/work'/('consumer'+secrets.token_hex(12));w.mkdir()
 for p,d in [(src,'Participant.lean'),(v/'Consumer.lean','Consumer.lean')]:shutil.copyfile(p,w/d)
 code=(w/'Consumer.lean').read_text()
 require(code.count('theorem consumer ')==1 and code.count('#print axioms consumer')==1 and 'mainTerm y' in code and 'IEANTN.primeCounting' in code and '1/5 < score f x' in code,'consumer')
 require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_tac|run_cmd|macro|elab)\b',code+'\n'+src.read_text()),'manual review '+k)
 r=sp.run(['/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',w,'--network-input',root/'compute/network/formal','--timeout','1200','--','python3','/network/tools/prove.py','--root','/work','--root','/network','--out','/work/b','Consumer'],capture_output=True)
 require(not r.returncode,(k,r.stdout[-450:],r.stderr[-220:]))
 b=parse((w/'b/compiled.json').read_bytes())['modules']
 log=(w/'b/Consumer.txt').read_bytes()
 require(set(b)=={'IEANTN.Vocabulary.PrimeCounting','IEANTN.Nodes.DudekPlatt.v3.Conclusions','Participant','Consumer'} and b['Participant']['source']==o['sha256']and b['Consumer']['source']==sha((v/'Consumer.lean').read_bytes())and all(not x['admit_warning'] for x in b.values()),k)
 require(b['Consumer']['log']==sha(log)and log.decode().splitlines().count("'Reaudit.consumer' depends on axioms: [propext, Classical.choice, Quot.sound]")==1,'closure '+k)
 print(k,'PASS',flush=True)
 return k,b
if __name__=='__main__':
 root=Path(sys.argv[1]).resolve()
 pins=load('freeze.json')['frozen_files']
 for x in ['tools/bwrap','tools/isolated_compute.py']:require(sha((root/x).read_bytes())==pins[x],x)
 keys=sorted((base/'consumers').iterdir())
 if len(sys.argv)>3:
  subset=set(sys.argv[3:]);keys=[v for v in keys if v.name in subset]
  require(len(keys)==len(subset),'unknown ID')
 require(keys,'missing inputs')
 with concurrent.futures.ThreadPoolExecutor(4)as ex:r=dict(ex.map(compile_one,keys))
 dest=Path(sys.argv[2])
 require(not dest.exists(),'use fresh receipt path')
 tmp=dest.with_suffix('.tmp')
 with tmp.open('x') as f:json.dump(r,f,indent=1,sort_keys=True)
 tmp.rename(dest)

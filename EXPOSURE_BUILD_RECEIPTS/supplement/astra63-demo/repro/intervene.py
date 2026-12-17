"""Delete and restore exact source text in a copy. The submitted consumer never changes."""
import json,re,sys,hashlib,secrets,subprocess as sp,shutil,os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import base,load,sha,require,parse
root=Path(sys.argv[1]).resolve()
dest=Path(sys.argv[2]);require(not dest.exists(),'fresh receipt')
pins=load('freeze.json')['frozen_files']
for x in ['tools/bwrap','tools/isolated_compute.py']:require(sha((root/x).read_bytes())==pins[x],x)
key='L3-R-d-formal-0'
src=root/'compute/network/formal/Solutions/Lcm.v2/LcmDev.lean'
orig=src.read_text()
require(sha(orig.encode())=='8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e','source drift')
home=base/'study/artifacts'/key
consumer=(home/'Answer.lean').read_bytes()
core=(home/'CoreLcm.lean').read_text()
def fragment(t,name):
 start=t.index('theorem Criterion.'+name+' ')
 nxt=re.search(r'^(?:theorem |end LcmDev|lemma |private |/-)',t[start+10:],re.M)
 require(nxt is not None,'end')
 return t[start:start+10+nxt.start()].strip()
member="σnorm_M_ge_σnorm_L'_mul"
control='Ln_div_M_gt'
removed=fragment(core,member);restore=fragment(orig,member);other=fragment(core,control)
require(removed==restore and core.count(removed)==1 and other==fragment(orig,control),'source identity')
require(member.encode() in consumer and control.encode() not in consumer,'use')
a,b=core.split(removed)
results=[]
for variant,new in [('baseline',core),('placebo',core.replace(other,'')),('withdraw',a+b),('restore',a+restore+b)]:
 w=root/'compute/work'/('remove'+secrets.token_hex(12));w.mkdir()
 (w/'CoreLcm.lean').write_text(new)
 (w/'Answer.lean').write_bytes(consumer)
 sp.run([sys.executable,'-IB',base/'port/audit.py',w/'Audit.lean'],check=True)
 cmd=['/usr/bin/python3','-I',root/'tools/isolated_compute.py','--work',w,'--network-input',root/'compute/network/noL','--timeout','1200','--','python3','/network/tools/prove.py','--root','/work','--root','/network','--out','/work/b','CoreLcm','Answer','Audit']
 r=sp.run(cmd,capture_output=True)
 m=w/'b';mods=parse((m/'progress.json').read_bytes())
 require(mods['CoreLcm']['source']==sha(new.encode()) and not mods['CoreLcm']['admit_warning'],'core did not compile')
 z=(m/'Answer.txt').read_text()
 audit=(m/'Audit.txt').read_text()if(m/'Audit.txt').exists()else ''
 ok=not r.returncode and all(audit.splitlines().count("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1 for n in ['deliver','consumed'])
 if variant=='withdraw':
  require(r.returncode!=0 and member in z and 'Answer'not in mods,'different failure '+z[-540:])
 else:
  require(ok and mods['Answer']['source']==sha(consumer)and 'LIBRARY LcmDev.Criterion.'+member in audit and 'LIBRARY LcmDev.Criterion.'+control not in audit,'dependency '+variant)
 results.append(dict(condition=variant,source=sha(new.encode()),rc=r.returncode,ok=ok,answerLog=sha(z.encode()),audit=sha(audit.encode()),diagnostic=z[:700]if not ok else '',modules=mods))
 print(variant,ok,flush=True)
tmp=dest.with_suffix('.tmp')
with tmp.open('x')as f:json.dump(dict(key=key,answer=sha(consumer),source=sha(orig.encode()),lemma=sha(restore.encode()),bytes=len(restore.encode()),member=member,control=control,results=results),f,ensure_ascii=False,indent=1)
tmp.rename(dest)

"""Supplemental Lean kernel replay of the staged, hashed modules against their imports."""
from pathlib import Path
import sys,os,hashlib,concurrent.futures,time,json,re,gzip
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import base,sha,require,parse,load,analyze
import rebuild as b
def sources(row):return {n:r['source'] for n,r in row.items()}
def expected(trials):
 wanted={k:sources(v)for k,v in load('study/consumer-builds.json').items()}
 wanted.update({k:sources(t['build'])for k,t in trials.items()if t['checked']})
 wanted['repair']={'Participant':load('consumers/P1-R-b-prose-0/origin.json')['sha256'],'Repair':sha((base/'repair/Repair.lean').read_bytes())}
 return wanted
def fingerprint(p):
 require(p.is_file() and not p.is_symlink(),'missing or unsafe file')
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def inventory(root,wanted):
 b.root=root
 for x in ['tools/bwrap','tools/isolated_compute.py']:require(fingerprint(root/x)==load('freeze.json')['frozen_files'][x],x)
 candidates=root/'compute/work'
 jobs={}
 for pref,sub in [('consumer','b'),('rerun','build'),('limit','')]:
  for work in sorted(candidates.glob(pref+'*')):
   if not re.fullmatch(pref+'[0-9a-f]{24}',work.name):continue
   located=work/sub
   require(located.resolve()==located,'unexpected path')
   if sub:
    comp=located/'compiled.json'
    if not comp.is_file():continue
    manifest=parse(comp.read_bytes())['modules']
    labels=sources(manifest)
   else:
    if not (work/'Repair.olean').exists():continue
    labels={n:fingerprint(work/(n+'.lean'))for n in ['Participant','Repair']}
   for k,expected in wanted.items():
    if labels!=expected or k in jobs:continue
    blobs={}
    for n,h in labels.items():
     require(re.fullmatch(r'\w+(?:\.\w+)*',n),'unexpected module')
     obj=located/(n.replace('.','/')+'.olean')
     require(obj.resolve()==obj,'unexpected module path')
     blobs[n]=fingerprint(obj)
     if sub:require(blobs[n]==manifest[n]['output'],'object hash')
     if not n.startswith('IEANTN.'):require(fingerprint(work/(n+'.lean'))==h,'source hash')
    jobs[k]=(work,sub,labels,blobs)
 require(jobs.keys()==wanted.keys(),sorted(wanted.keys()-jobs.keys()))
 return jobs
def check(item):
 k,(work,sub,labels,blobs)=item
 modules=sorted(blobs)
 require(len(modules)>0,'target required')
 cmd=['/bin/bash','--noprofile','--norc','-c','export LEAN_PATH=/work/'+sub+':$LEAN_PATH LEAN_NUM_THREADS=2; exec leanchecker -v "$@"','replay',*modules]
 start=time.monotonic()
 r=b.sandbox(work,cmd)
 require(r.returncode==0 and not r.stderr and sorted(r.stdout.decode().splitlines())==['replaying '+n for n in modules],(k,r.stdout[-300:],r.stderr[-300:]))
 sec=round(time.monotonic()-start,3)
 print(k,len(modules),'replayed',sec,flush=True)
 return k,dict(files=labels,olean=blobs,rc=r.returncode,stdout=sha(r.stdout),order=r.stdout.decode().splitlines(),seconds=sec)
def verify(doc,q):
 w=expected({z['key']:z['typed']for z in doc['sessions']if 'typed'in z})
 require(w.keys()==q.keys(),'kernel replay coverage')
 for k,labels in w.items():
  item=q[k]
  require(item['files']==labels and item['olean'].keys()==labels.keys(),'modules')
  require(all(re.fullmatch('[a-f0-9]{64}',v)for v in item['olean'].values()),'binary hashes')
  require(type(item['rc'])is int and item['rc']==0 and item['seconds']>0,'kernel replay')
  require(sorted(item['order'])==['replaying '+n for n in sorted(labels)]and sha(('\n'.join(item['order'])+'\n').encode())==item['stdout'],'receipt')
if __name__=='__main__':
 root=Path(sys.argv[1]).resolve();out=Path(sys.argv[2]);require(not out.exists(),'fresh receipt')
 doc=parse(gzip.decompress((base/'study/trials.json.gz').read_bytes()))
 require(analyze(doc)==load('study/results.json'),'score')
 jobs=inventory(root,expected({v['key']:v['typed'] for v in doc['sessions']if 'typed'in v}))
 with concurrent.futures.ThreadPoolExecutor(3)as ex:q=dict(ex.map(check,jobs.items()))
 verify(doc,q)
 tmp=out.with_suffix('.tmp')
 with tmp.open('x')as f:json.dump(q,f,indent=1,sort_keys=True)
 tmp.rename(out)

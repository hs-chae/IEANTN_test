"""Run the same additional post-study consumer with four different original submissions."""
import sys,os,json,shutil,time,concurrent.futures
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'repro'))
import rebuild as b
from analyze import require,base,sha,parse,load
from kernel import check
views=['formal','NL','prose','noL']
def agent(arm):
 key='L3-R-d-'+arm+'-0'
 src=(base/'study/artifacts'/key/'Answer.lean').read_bytes()
 if arm=='formal':
  require(src.startswith(b'import CoreLcm\n'),'import drift')
  return key,src.replace(b'import CoreLcm\n',b'import LcmDev\n',1)
 return key,src
def verify(v):
 require(set(v)==set(views),'all routes')
 for arm,receipt in v.items():
  key,src=agent(arm);m=receipt['modules']
  require(receipt['key']==key and m['Agent']['source']==sha(src),'participant linkage')
  for mod in ['Propagate','Trace','Instance']:
   require(m[mod]['source']==sha((here/(mod+'.lean')).read_bytes()),'downstream source')
  require(m['LcmDev']['source']=='8dc217996e2794218def65ba4269cd8208f8f70740f0bb95b0c0dcca8f5ed14e','LcmDev')
  require(set(m)=={'Propagate','Agent','Trace','Instance','LcmDev','IEANTN.Nodes.Dusart2018.v1.Conclusions','IEANTN.Nodes.Lcm.v2.Conclusions','IEANTN.Vocabulary.PrimeGaps'},'modules')
  require(all(z['admit_warning']is False for z in m.values()),'warning')
  for name,names in {'Agent':['deliver'],'Propagate':['Propagate.original','Propagate.quantitative'],'Instance':['fromDusart'],'Trace':[]}.items():
   log=receipt['logs'][name]
   require(m[name]['log']==sha(log.encode()),'log digest')
   for n in names:require(log.splitlines().count("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]")==1,n)
  deps=['Propagate.quantitative','Propagate.margin','Propagate.budget','deliver',"LcmDev.Criterion.mk'",'LcmDev.prod_epsilon_le','LcmDev.prod_epsilon_ge']
  extra=['LcmDev.Criterion.weighted','LcmDev.Criterion.unchanged',"LcmDev.Criterion.σnorm_M_ge_σnorm_L'_mul"]
  expect=[]
  for root in ['Propagate.original','fromDusart']:
   expect.extend('ACTIVE '+root+' '+n for n in deps)
   if arm=='formal':expect.extend('AGENT '+root+' '+n for n in extra)
  require(sorted(receipt['logs']['Trace'].splitlines())==sorted(expect),'dependency trace '+key)
  t=receipt['kernel']
  require(t['rc']==0 and t['files']=={n:a['source'] for n,a in m.items()}and t['olean']=={n:a['output']for n,a in m.items()},'kernel inputs')
  require(sorted(t['order'])==['replaying '+n for n in sorted(m)] and sha(('\n'.join(t['order'])+'\n').encode())==t['stdout'],'replay')
def run(arm):
 k,src=agent(arm)
 w=b.stage();(w/'Agent.lean').write_bytes(src)
 for f in here.glob('*.lean'):shutil.copyfile(f,w/f.name)
 r=b.sandbox(w,['python3','-IB','/network/tools/prove.py','--root','/work','--root','/network','--root','/network/Solutions/Lcm.v2','--out','/work/b','Trace'],'formal')
 require(r.returncode==0,(k,w.name,r.stdout[-900:],r.stderr[-240:]))
 p=w/'b'
 m=parse((p/'compiled.json').read_bytes())['modules']
 logs={n:(p/(n+'.txt')).read_text()for n in ['Agent','Propagate','Instance','Trace']}
 for n,r in m.items():require(sha((p/(n.replace('.','/')+'.olean')).read_bytes())==r['output'],'artifact')
 _,v=check((k,(w,'b',{n:r['source'] for n,r in m.items()},{n:r['output']for n,r in m.items()})))
 return arm,dict(key=k,modules=m,logs=logs,kernel=v)
if __name__=='__main__':
 b.root=Path(sys.argv[1]).resolve()
 dest=Path(sys.argv[2]);require(not dest.exists(),'fresh receipt')
 pins=load('freeze.json')['frozen_files']
 for n in ['tools/bwrap','tools/isolated_compute.py']:require(sha((b.root/n).read_bytes())==pins[n],n)
 with concurrent.futures.ThreadPoolExecutor(3)as ex:q=dict(ex.map(run,views))
 verify(q)
 tmp=dest.with_suffix('.tmp')
 with tmp.open('x') as f:json.dump(q,f,indent=1,sort_keys=True,ensure_ascii=False)
 tmp.rename(dest);print('All four substitutions and axiom checks passed')

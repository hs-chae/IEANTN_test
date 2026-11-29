#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Source-cold replay of the complete fixed-input psi program and math consumer.
Run inside an owned300GiB/noSwap resource supervisor; no application cache is used.
"""
import argparse,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
MANIFEST_SHA='6bc4f713977eba4bb07dc3316512d288699d52a79b3724d69c676b3c1b4f0a98'

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):
    need(p.is_file()and not p.is_symlink(),'missing or aliased file '+str(p))
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    def pairs(rows):
        d={}
        for key,value in rows:
            need(key not in d,'duplicate JSON key '+key);d[key]=value
        return d
    def bad(value):raise ValueError('nonfinite JSON '+value)
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)
def publish(p,value):
    need(not p.exists(),'fresh receipt required')
    tmp=p.with_name('.'+p.name+'.pending');tmp.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n')
    os.link(tmp,p);tmp.unlink()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--preflight-only',action='store_true')
    a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required')
    manifest_path=HERE/'PSI_SOURCE_MANIFEST.json';need(sha(manifest_path)==MANIFEST_SHA,'locked source manifest changed')
    manifest=load(manifest_path);rows=manifest['modules']
    need(len(rows)==28 and [r['module']for r in rows]==manifest['module_order'],'exact28module source cone required')
    need(len(set(manifest['module_order']))==28,'duplicate source module')
    for row in rows:
        p=ROOT/row['source'];need(p.resolve().is_relative_to(ROOT)and sha(p)==row['sha256'],'source identity changed '+row['module'])
    csource=ROOT/manifest['C_source'];need(sha(csource)==manifest['C_source_sha256'],'actual numerical C source changed')
    a.out.mkdir(parents=True)
    context_path=a.out/'validated-context.json'
    subprocess.run([sys.executable,str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),'--from-context',str(a.context),'--output',str(context_path)],check=True)
    context=load(context_path)
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE','modules':28,'manifest_sha256':MANIFEST_SHA,'context_sha256':sha(context_path)});return
    membership=Path('/proc/self/cgroup').read_text().strip().split(':',2)
    need(len(membership)==3 and membership[0]=='0','cgroupv2 required')
    cg=Path('/sys/fs/cgroup')/membership[2].lstrip('/')
    need((cg/'memory.max').read_text().strip()==str(300*2**30)and(cg/'memory.swap.max').read_text().strip()=='0','owned300GiB/noSwap supervisor required')
    generated=a.out/'generated-front-end'
    subprocess.run([sys.executable,'-B',str(HERE/'generate_frontend.py'),'--source',str(csource),'--stem','FinitePsiEndpoint','--namespace','RHFrontier.FinitePsiEndpointPV','--out',str(generated)],check=True)
    for name in ['FinitePsiEndpointAST','FinitePsiEndpointSource','FinitePsiEndpointExecution']:
        need((generated/(name+'.lean')).read_bytes()==(HERE/'lean'/(name+'.lean')).read_bytes(),'generated source/AST/model mismatch '+name)
    subprocess.run([sys.executable,'-B',str(HERE/'reproduce_c.py'),'--source',str(csource),'--out',str(a.out/'physical'),'--expected','0'],check=True)
    source=a.out/'source';objects=a.out/'objects';source.mkdir();objects.mkdir();environment=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+context['generic_lean_path']);receipts=[];start=time.monotonic()
    for index,row in enumerate(rows):
        m=row['module'];original=ROOT/row['source'];snapshot=source/Path(*m.split('.')).with_suffix('.lean');snapshot.parent.mkdir(parents=True,exist_ok=True);snapshot.write_bytes(original.read_bytes());target=objects/Path(*m.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);tag=f'{index+1:02}-'+m.replace('.','_');command=['prlimit','--as=unlimited','--stack=268435456','--',context['compiler'],'-j2','--root='+str(source.resolve()),'-o',str(target.resolve()),str(snapshot.resolve())];t=time.monotonic()
        with(a.out/(tag+'.stdout')).open('xb')as out,(a.out/(tag+'.stderr')).open('xb')as err:result=subprocess.run(['/usr/bin/time','-v','-o',str(a.out/(tag+'.time')),*command],cwd=source,env=environment,stdout=out,stderr=err)
        text=(a.out/(tag+'.stdout')).read_text()+'\n'+(a.out/(tag+'.stderr')).read_text();resource=(a.out/(tag+'.time')).read_text();rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',resource)
        receipt={'module':m,'source_sha256':row['sha256'],'returncode':result.returncode,'seconds':time.monotonic()-t,'command':command,'peak_RSS_KiB':int(rss[1])if rss else None,'object_sha256':sha(target)if target.exists()else None,'stdout_sha256':sha(a.out/(tag+'.stdout')),'stderr_sha256':sha(a.out/(tag+'.stderr')),'time_sha256':sha(a.out/(tag+'.time'))};publish(a.out/(tag+'.COMPILED.json'),receipt);receipts.append(receipt)
        need(result.returncode==0 and target.exists(),'compiler failed '+m);need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text,re.I)is None,'compiler error diagnostic '+m);need(sha(original)==row['sha256'],'source changed during compiler '+m);print('SOURCE_COLD_KERNEL_RC0 '+m,flush=True)
    audit=(a.out/'28-FinitePsiTrustAudit.stdout').read_text();need('PSI_TRUST_AUDIT_PASS roots=9 edges=7'in audit,'missing complete typed closure audit');need(len(re.findall(r'PSI_AXIOMS ',audit))==9 and len(re.findall(r'PSI_EDGE ',audit))==7,'incorrect root/edge coverage')
    for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', '\n'.join((a.out/(f'{i+1:02}-'+r['module'].replace('.','_')+'.stdout')).read_text()for i,r in enumerate(rows)),re.S):need(set(x.strip()for x in group.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'},'unapproved axiom')
    need(sha(manifest_path)==MANIFEST_SHA,'manifest changed');need(sha(csource)==manifest['C_source_sha256'],'C source changed')
    disk=sum(p.stat().st_size for p in a.out.rglob('*')if p.is_file());events=(cg/'memory.events').read_text();need(re.search(r'^oom_kill [1-9]',events,re.M)is None,'OOM in replay')
    publish(a.out/'RESULT.json',{'status':'PASS_COMPLETE_28MODULE_SOURCE_COLD_PSI_08033_AND_MATCHED_KERNEL_CONTROL','modules':28,'application_objects_reused':False,'seconds':time.monotonic()-start,'C_source_sha256':sha(csource),'manifest_sha256':MANIFEST_SHA,'driver_sha256':sha(Path(__file__)),'context_sha256':sha(context_path),'compiler_sha256':context['compiler_sha256'],'actual_kernel_cgroup_peak_bytes':int((cg/'memory.peak').read_text())if(cg/'memory.peak').is_file()else None,'kernel_cgroup_peak_available':(cg/'memory.peak').is_file(),'peak_measurement_note':'Compiler peak RSS measured by /usr/bin/time; cgroup memory.peak is optional and null when unavailable. The supervising resource receipt independently records sampled cgroup usage.','max_individual_compiler_RSS_KiB':max(r['peak_RSS_KiB']or 0 for r in receipts),'final_artifact_disk_bytes':disk,'memory_events':events,'rows':receipts,'native_mutation_tests_in_theorem_imports':False,'general_arbitrary_grid_program_refinement_claimed':False})
    print('PASS_COMPLETE_28MODULE_SOURCE_COLD_PSI_08033_AND_MATCHED_KERNEL_CONTROL',flush=True)
if __name__=='__main__':main()

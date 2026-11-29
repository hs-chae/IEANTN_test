#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Regenerate C correspondence candidates and replay all27 moment application modules.
Only the pinned generic context is reusable. Execute inside an admitted owned cgroup.
"""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
MANIFEST_SHA='567ec0c218be96769c36a43b7bf77bb4ccbe57305b9c9c84d1aaeac7a2f39d8b'
def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):
    need(p.is_file()and not p.is_symlink(),'missing or aliased input '+str(p))
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    def pairs(rows):
        out={}
        for key,value in rows:
            need(key not in out,'duplicate JSON key '+key);out[key]=value
        return out
    def bad(value):raise ValueError('nonfinite JSON '+value)
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)
def publish(path,value):
    need(not os.path.lexists(path),'fresh receipt required')
    tmp=path.with_name('.'+path.name+'.pending');tmp.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n');os.link(tmp,path);tmp.unlink()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--preflight-only',action='store_true')
    a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required')
    manifest_path=HERE/'MOMENT_SOURCE_MANIFEST.json';need(sha(manifest_path)==MANIFEST_SHA,'locked moment manifest changed');m=load(manifest_path);rows=m['modules'];order=m['module_order']
    need(len(rows)==27 and order==[r['module']for r in rows]and len(set(order))==27,'exact27module inventory required');done=set()
    for r in rows:
        need(re.fullmatch('[A-Za-z0-9_.]+',r['module'])is not None and '..'not in r['module'],'invalid module identity');source=ROOT/r['source'];need(source.resolve().is_relative_to(ROOT)and sha(source)==r['sha256'],'changed source '+r['module']);need(all(x not in order or x in done for x in r['imports']),'non-topological inventory');done.add(r['module'])
    csource=ROOT/m['C_source'];need(sha(csource)==m['C_source_sha256'],'changed moment C source');a.out.mkdir(parents=True);shutil.copyfile(manifest_path,a.out/'MANIFEST.json');shutil.copyfile(Path(__file__),a.out/'driver.executed.py')
    validated=a.out/'validated-context.json';subprocess.run([sys.executable,'-B',str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),'--from-context',str(a.context),'--output',str(validated)],check=True);context=load(validated)
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE','modules':27,'manifest_sha256':MANIFEST_SHA,'context_sha256':sha(validated)});return
    membership=Path('/proc/self/cgroup').read_text().strip().split(':',2);need(len(membership)==3 and membership[0]=='0','owned cgroupv2 required');cg=Path('/sys/fs/cgroup')/membership[2].lstrip('/');need((cg/'memory.max').read_text().strip().isdigit()and 64*2**30<=int((cg/'memory.max').read_text())<=300*2**30 and(cg/'memory.swap.max').read_text().strip()=='0','admitted64..300GiB/noSwap cgroup required')
    start=time.monotonic();generated=a.out/'generated-frontend';subprocess.run([sys.executable,'-B',str(HERE/'generate_frontend.py'),'--source',str(csource),'--stem','FapMoment','--namespace','RHFrontier.FapMomentPV','--out',str(generated)],check=True)
    for suffix in ['AST','Source','Execution']:need((generated/('FapMoment'+suffix+'.lean')).read_bytes()==(HERE/'lean'/('FapMoment'+suffix+'.lean')).read_bytes(),'source/AST/execution regeneration differs '+suffix)
    subprocess.run([sys.executable,'-B',str(HERE/'reproduce_c.py'),'--source',str(csource),'--out',str(a.out/'physical'),'--expected',m['C_expected_stdout'].rstrip('\n')],check=True)
    sources=a.out/'sources';objects=a.out/'objects';sources.mkdir();objects.mkdir();env=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+context['generic_lean_path']);receipts=[]
    try:
        for r in rows:
            module=r['module'];relative=Path(*module.split('.'));snapshot=sources/relative.with_suffix('.lean');snapshot.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/r['source'],snapshot);target=objects/relative.with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);tag=module.replace('.','_');cmd=['prlimit','--as=unlimited','--stack=268435456','--',context['compiler'],'-j1','--root='+str(sources.resolve()),'-o',str(target.resolve()),str(snapshot.resolve())];t=time.monotonic()
            with(a.out/(tag+'.stdout')).open('xb')as out,(a.out/(tag+'.stderr')).open('xb')as err:res=subprocess.run(['/usr/bin/time','-v','-o',str(a.out/(tag+'.time')),*cmd],cwd=sources,env=env,stdout=out,stderr=err)
            logs=(a.out/(tag+'.stdout')).read_text()+'\n'+(a.out/(tag+'.stderr')).read_text();usage=(a.out/(tag+'.time')).read_text();rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',usage);receipt={'module':module,'source_sha256':sha(snapshot),'object_sha256':sha(target)if target.exists()else None,'returncode':res.returncode,'seconds':time.monotonic()-t,'peak_RSS_KiB':int(rss[1])if rss else None,'command':cmd,'stdout_sha256':sha(a.out/(tag+'.stdout')),'stderr_sha256':sha(a.out/(tag+'.stderr')),'time_sha256':sha(a.out/(tag+'.time'))};publish(a.out/(tag+'.COMPILED.json'),receipt);receipts.append(receipt);need(res.returncode==0 and target.is_file(),'kernel compiler failed '+module);need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',logs,re.I)is None,'kernel diagnostic '+module);need(sha(ROOT/r['source'])==r['sha256'],'source changed during build '+module);print('MOMENT_SOURCE_COLD_KERNEL_RC0 '+module,flush=True)
        audit=(a.out/'FapMomentTrustAudit.stdout').read_text();need(m['audit_marker']in audit,'typed audit marker absent');need(audit.count(m['axiom_marker'])==10 and audit.count(m['edge_marker'])==7,'incomplete root/edge audit')
        # The typed audit itself computes each complete transitive axiom set and rejects extras.
        need(sha(manifest_path)==MANIFEST_SHA and sha(csource)==m['C_source_sha256'],'manifest or source changed');events=(cg/'memory.events').read_text();need(re.search(r'^oom_kill [1-9]',events,re.M)is None,'OOM in replay');publish(a.out/'RESULT.json',{'status':'PASS_COMPLETE_27_MODULE_SOURCE_COLD_MOMENTS_WITH_MATCHED_KERNEL_CONTROL','modules':27,'roots':10,'edges':7,'application_objects_reused':False,'actual_C_frontend_regenerated_and_compared':True,'physical_C_four_builds':True,'seconds':time.monotonic()-start,'manifest_sha256':MANIFEST_SHA,'compiler_sha256':context['compiler_sha256'],'context_sha256':sha(validated),'driver_sha256':sha(Path(__file__)),'kernel_cgroup_peak_bytes':int((cg/'memory.peak').read_text())if(cg/'memory.peak').is_file()else None,'max_individual_compiler_RSS_KiB':max(r['peak_RSS_KiB']or 0 for r in receipts),'memory_events':events,'disk_bytes':sum(p.stat().st_size for p in a.out.rglob('*')if p.is_file()),'rows':receipts});print('PASS_COMPLETE_27_MODULE_SOURCE_COLD_MOMENTS_WITH_MATCHED_KERNEL_CONTROL',flush=True)
    except BaseException as error:
        publish(a.out/'FAILURE.json',{'status':'NO_COMPLETE_ACCEPTANCE','error':str(error),'seconds':time.monotonic()-start,'completed':receipts});raise
if __name__=='__main__':main()

#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Resume a hash-checked prefix of this study's public source-cold replay.
Only objects produced by the pinned public cold driver in the supplied prior run
may be reused. No older application bank is searched or put on LEAN_PATH.
A combined receipt explicitly labels the result modular, not a single fresh run.
"""
import argparse,concurrent.futures,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
import reproduce_population_source as base
need,sha,load,publish=base.need,base.sha,base.load,base.publish
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
EXPECTED_COLD_DRIVER='2ec813f990b600ce346b7d3506cc1a26608035969a28fa865ec523ae5cb18b98'
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--manifest',type=Path,required=True)
    ap.add_argument('--manifest-sha256',required=True)
    ap.add_argument('--prior-run',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=12)
    ap.add_argument('--preflight-only',action='store_true')
    ap.add_argument('--physical',action='store_true')
    a=ap.parse_args();need(1<=a.workers<=20,'one to twenty workers required');need(not os.path.lexists(a.out),'fresh output required');need(sha(a.manifest)==a.manifest_sha256,'locked manifest changed');manifest=load(a.manifest);need(a.manifest_sha256 in {'e0e8d787a52944f02c810717610de5048d6708bbda8e6badb38900ca7b9d7d6b','9a02b12503f86f71ab550cacdf17f0ffdfee39832c5c94dda4b58b004b52499f'},'only the two locked study cones may resume');rows=manifest['modules'];order=manifest['module_order'];by={r['module']:r for r in rows};need(len(by)==len(rows)==len(order)and set(by)==set(order),'exact unique module inventory required');need(manifest['roots']and set(manifest['roots'])<=set(by),'final roots absent');prior=a.prior_run.resolve(strict=True)
    need(sha(prior/'MANIFEST.json')==a.manifest_sha256,'prior manifest differs');need(sha(prior/'driver.executed.py')==EXPECTED_COLD_DRIVER==sha(HERE/'reproduce_population_source.py'),'prior driver is not the pinned public source-cold driver');need(not(prior/'RESULT.json').exists(),'a completed replay needs no incomplete-prefix resume')
    a.out.mkdir(parents=True);shutil.copyfile(a.manifest,a.out/'MANIFEST.json');shutil.copyfile(Path(__file__),a.out/'driver.executed.py');validated=a.out/'validated-context.json';subprocess.run([sys.executable,'-B',str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),'--from-context',str(a.context),'--output',str(validated)],check=True);context=load(validated);prior_context=load(prior/'validated-context.json');need(context['compiler_sha256']==prior_context['compiler_sha256']and context['generic_lean_path']==prior_context['generic_lean_path'],'prior compiler/generic context differs')
    snapshots={}
    for r in rows:
        module=r['module'];need(re.fullmatch('[A-Za-z0-9_.]+',module)is not None and '..'not in module,'invalid module');group=r.get('group','ordinary');need(re.fullmatch('[A-Za-z0-9_-]+',group)is not None,'invalid group');source_root=prior/'sources'/group;snapshot=source_root/Path(*module.split('.')).with_suffix('.lean');need(sha(snapshot)==r['sha256'],'prior source differs '+module)
        if not r.get('generated',False):need(sha(base.original_path(r))==r['sha256'],'current source differs '+module)
        snapshots[module]=(snapshot,source_root)
    for r in manifest.get('sidecars',[]):
        relative=Path(r['file']);need(not relative.is_absolute()and'..'not in relative.parts,'sidecar traversal');need(sha(prior/'sources'/r['group']/relative)==r['sha256'],'prior regenerated numeric sidecar differs '+r['file'])
    prefix={}
    for p in sorted(prior.glob('*.COMPILED.json')):
        r=load(p);module=r['module'];need(module in by and module not in prefix,'unexpected/duplicate prior module');need(r['returncode']==0,'prior failed module cannot be accepted');need(r['source_sha256']==by[module]['sha256'],'prior compiler source differs');relative=Path(*module.split('.')).with_suffix('.olean');need(sha(prior/'objects'/relative)==r['object_sha256'],'prior compiled object differs '+module);tag=module.replace('.','_')
        for extension,key in [('stdout','stdout_sha256'),('stderr','stderr_sha256'),('time','time_sha256')]:need(sha(prior/(tag+'.'+extension))==r[key],'prior compiler log differs '+module)
        logs=(prior/(tag+'.stdout')).read_text()+'\n'+(prior/(tag+'.stderr')).read_text();need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',logs,re.I)is None,'prior diagnostic '+module);prefix[module]={'receipt':str(p),'receipt_sha256':sha(p),'compiled':r}
    need(prefix,'empty prior prefix; use the clean driver');need(not set(manifest['roots'])<=set(prefix),'final audit already compiled; resolve prior aggregate instead of a partial resume')
    for module in prefix:
        need(all(dep not in by or dep in prefix for dep in by[module]['imports']),'prior prefix dependency is incomplete '+module)
    publish(a.out/'PREFIX_ACCEPTANCE.json',{'status':'VALIDATED_ONLY_THIS_PRIOR_SOURCE_COLD_PREFIX_NOT_A_COMPLETE_PROOF','prior_run':str(prior),'public_prior_driver_sha256':EXPECTED_COLD_DRIVER,'manifest_sha256':a.manifest_sha256,'modules':prefix,'all_prior_regenerated_source_and_CSV_hashes_rechecked':True,'older_application_banks_used':False,'ignored_unreceipted_objects':[str(p.relative_to(prior/'objects'))for p in (prior/'objects').rglob('*.olean')if str(p.relative_to(prior/'objects').with_suffix('')).replace('/','.')not in prefix]})
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_VALIDATED_CURRENT_STUDY_PREFIX_NO_COMPLETE_ACCEPTANCE','prior_modules':len(prefix),'pending_modules':len(rows)-len(prefix),'manifest_sha256':a.manifest_sha256});return
    membership=Path('/proc/self/cgroup').read_text().strip().split(':',2);need(len(membership)==3 and membership[0]=='0','owned cgroupv2 required');cg=Path('/sys/fs/cgroup')/membership[2].lstrip('/');need((cg/'memory.max').read_text().strip()==str(300*2**30)and(cg/'memory.swap.max').read_text().strip()=='0','admitted300GiB/noSwap resume required');start=time.monotonic()
    if a.physical:subprocess.run([sys.executable,'-B',str(HERE/'reproduce_c.py'),'--source',str(HERE/'population_fft_recursive_v3.c'),'--out',str(a.out/'physical'),'--expected','1681334247971481155'],check=True)
    objects=a.out/'objects';objects.mkdir();done=set(prefix);scheduled=set(prefix);receipts=[]
    for module,r in prefix.items():
        relative=Path(*module.split('.')).with_suffix('.olean');target=objects/relative;target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(prior/'objects'/relative,target);need(sha(target)==r['compiled']['object_sha256'],'prefix copy differs')
    environment=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+context['generic_lean_path']);futures={};failures=[]
    # Measured inherited N24 leaves were ~4–10GiB; reserve12 each. One
    # exceptionally large syntax/rational helper can coexist with bounded leaves.
    def cost(module):
        if module=='W4D24Final':return 64
        if by[module].get('group')=='old-w4-24':return 12
        if module in ['WindowRationalBridge','WindowMaximum','WindowInputBounds','WindowPositiveArea','FapFFTInput','FFTSource','FFTRecursiveSource','FapFFTSource','FapFFTRecursiveSource','WindowSource','PopulationFFT3RecursiveSource','W4Convert3RecursiveSource']:return 128
        return 24
    def compile_one(module):
        r=by[module];snapshot,source_root=snapshots[module];target=objects/Path(*module.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);tag=module.replace('.','_');command=['prlimit','--as=unlimited','--stack=268435456','--',context['compiler'],'-j1','--root='+str(source_root.resolve()),'-o',str(target.resolve()),str(snapshot.resolve())];began=time.monotonic()
        with(a.out/(tag+'.stdout')).open('xb')as out,(a.out/(tag+'.stderr')).open('xb')as err:result=subprocess.run(['/usr/bin/time','-v','-o',str(a.out/(tag+'.time')),*command],cwd=source_root,env=environment,stdout=out,stderr=err)
        logs=(a.out/(tag+'.stdout')).read_text()+'\n'+(a.out/(tag+'.stderr')).read_text();usage=(a.out/(tag+'.time')).read_text();rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',usage);receipt={'module':module,'source_sha256':sha(snapshot),'object_sha256':sha(target)if target.is_file()else None,'returncode':result.returncode,'seconds':time.monotonic()-began,'peak_RSS_KiB':int(rss[1])if rss else None,'command':command,'stdout_sha256':sha(a.out/(tag+'.stdout')),'stderr_sha256':sha(a.out/(tag+'.stderr')),'time_sha256':sha(a.out/(tag+'.time'))};publish(a.out/(tag+'.COMPILED.json'),receipt);need(result.returncode==0 and target.is_file(),'kernel failed '+module);need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',logs,re.I)is None,'kernel diagnostic '+module);need(sha(snapshot)==r['sha256'],'source changed '+module);print('MODULAR_SOURCE_COLD_KERNEL_RC0 '+module,flush=True);return receipt
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers)as pool:
            while len(done)<len(rows):
                reserved=sum(cost(module)for module in futures.values())
                for module in order:
                    if len(futures)>=a.workers:break
                    if module in scheduled or reserved+cost(module)>240:continue
                    if not all(dep not in by or dep in done for dep in by[module]['imports']):continue
                    futures[pool.submit(compile_one,module)]=module;scheduled.add(module);reserved+=cost(module)
                need(futures,'stalled/cyclic pending closure');finished,_=concurrent.futures.wait(futures,return_when=concurrent.futures.FIRST_COMPLETED)
                for future in finished:
                    module=futures.pop(future)
                    try:receipt=future.result();receipts.append(receipt);done.add(module)
                    except BaseException as error:failures.append({'module':module,'error':str(error)})
                need(not failures,'module failures '+str(failures))
        root_logs='\n'.join((a.out/(module.replace('.','_')+'.stdout')).read_text()for module in manifest['roots']);need(manifest['audit_marker']in root_logs,'final audit absent');need(root_logs.count('POPULATION_AXIOMS ')==13,'root census incomplete');need(root_logs.count('POPULATION_EDGE ')==(7 if'standalone'in manifest['scope']else 9),'edge census incomplete')
        for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',root_logs,re.S):need(set(x.strip()for x in group.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'},'unapproved final axiom')
        need(sha(a.manifest)==a.manifest_sha256,'manifest changed');events=(cg/'memory.events').read_text();need(re.search(r'^oom_kill [1-9]',events,re.M)is None,'OOM in resume');publish(a.out/'RESULT.json',{'status':'PASS_COMPLETE_MODULAR_SOURCE_COLD_POPULATION_CONE_CURRENT_STUDY_PREFIX_ONLY','scope':manifest['scope'],'modules':len(rows),'prior_fresh_modules':len(prefix),'newly_compiled_modules':len(receipts),'workers':a.workers,'older_application_banks_used':False,'single_monolithic_run_claimed':False,'prior_run':str(prior),'prior_prefix_receipt_sha256':sha(a.out/'PREFIX_ACCEPTANCE.json'),'manifest_sha256':a.manifest_sha256,'driver_sha256':sha(Path(__file__)),'compiler_sha256':context['compiler_sha256'],'context_sha256':sha(validated),'seconds_this_phase':time.monotonic()-start,'prior_accepted_module_seconds':sum(r['compiled']['seconds']for r in prefix.values()),'new_compiler_seconds':sum(r['seconds']for r in receipts),'kernel_cgroup_peak_bytes':int((cg/'memory.peak').read_text())if(cg/'memory.peak').is_file()else None,'max_individual_compiler_RSS_KiB':max([r['peak_RSS_KiB']or 0 for r in receipts]+[r['compiled']['peak_RSS_KiB']or 0 for r in prefix.values()]),'memory_events':events,'disk_bytes':sum(p.stat().st_size for p in a.out.rglob('*')if p.is_file()),'prior_numeric_sidecars_all_rehashed':True,'physical_C_executed_in_this_phase':a.physical,'rows':receipts});print('PASS_COMPLETE_MODULAR_SOURCE_COLD_POPULATION_CONE_CURRENT_STUDY_PREFIX_ONLY',flush=True)
    except BaseException as error:
        publish(a.out/'FAILURE.json',{'status':'NO_COMPLETE_ACCEPTANCE','error':str(error),'prior_accepted_modules':len(prefix),'newly_compiled':receipts,'seconds':time.monotonic()-start});raise
if __name__=='__main__':main()

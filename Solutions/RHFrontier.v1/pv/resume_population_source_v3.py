#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Resume the corrected, explicitly bound population source cone.
Reuses only hash-validated successful proof objects from this study's admitted
cold runs. Removed/mismatching modules and their dependents are recompiled.
Failed attempts, old drivers and manifests are preserved rather than rewritten.
"""
import argparse, concurrent.futures, json, os, re, shutil, subprocess, sys, time
from pathlib import Path
import reproduce_population_source as base
need, sha, load, publish = base.need, base.sha, base.load, base.publish
HERE=Path(__file__).resolve().parent; ROOT=HERE.parents[2]
CORRECTED={
 '586ad2dd2184d4dc850307cd3dbab5fa98cb90a7b23183f123295baaf8148dac',
 '99bd448c98355dcd79687167b40398c8309ab7475a843cb1116696da72bc8eb9'}
PRIOR_MANIFESTS={
 'e0e8d787a52944f02c810717610de5048d6708bbda8e6badb38900ca7b9d7d6b',
 '9a02b12503f86f71ab550cacdf17f0ffdfee39832c5c94dda4b58b004b52499f'}
# Pinned original numerical/source compiler driver; v2 merely validates/schedules
# that driver's current-study prefix. Neither permits an older application bank.
BASE_DRIVER='2ec813f990b600ce346b7d3506cc1a26608035969a28fa865ec523ae5cb18b98'
RESUME_V2_DRIVER='9e4c25302e2d8c4460967e769edaea030ca2d5424ca5fc935f25f5168d93506f'

def current_module_path(directory,row):
    return directory/'sources'/row.get('group','ordinary')/Path(*row['module'].split('.')).with_suffix('.lean')

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--manifest',type=Path,required=True)
    ap.add_argument('--manifest-sha256',required=True)
    ap.add_argument('--prior-run',type=Path,action='append',required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=12)
    ap.add_argument('--preflight-only',action='store_true')
    a=ap.parse_args(); need(not os.path.lexists(a.out),'fresh output required');need(1<=a.workers<=12,'one to twelve workers')
    need(a.manifest_sha256 in CORRECTED and sha(a.manifest)==a.manifest_sha256,'only reviewed corrected manifests accepted')
    need(sha(HERE/'reproduce_population_source.py')==BASE_DRIVER,'pinned source-cold driver changed')
    manifest=load(a.manifest);rows=manifest['modules'];order=manifest['module_order'];by={r['module']:r for r in rows}
    need(len(by)==len(rows)==len(order)and set(by)==set(order),'unique complete module inventory required')
    need(set(manifest['roots'])<=set(by)and manifest['roots'],'missing root')
    ledger=manifest['resolution_ledger'];need(set(ledger)==set(by),'exact source-resolution ledger required')
    for module,r in by.items():
        need(re.fullmatch('[A-Za-z0-9_.]+',module)is not None and'..'not in module,'invalid module')
        need(ledger[module]['sha256']==r['sha256'],'binding hash differs')
        distinct={x['sha256']for x in ledger[module]['all_candidates']}
        need(len(distinct)==ledger[module]['distinct_source_hashes'],'invalid collision census')
        if len(distinct)>1:
            need(module=='PopulationSourceFinal'and ledger[module]['explicit_reviewed_disambiguation']and r['source']=='Solutions/RH080Next.v1/pv/lean/PopulationSourceFinal.lean','unreviewed ambiguous logical name')
        if not r.get('generated',False):need(sha(base.original_path(r))==r['sha256'],'current selected source changed '+module)
    need(len(set(p.resolve()for p in a.prior_run))==len(a.prior_run),'duplicate prior run')
    a.out.mkdir(parents=True);shutil.copyfile(a.manifest,a.out/'MANIFEST.json');shutil.copyfile(Path(__file__),a.out/'driver.executed.py')
    context_file=a.out/'validated-context.json';subprocess.run([sys.executable,'-B',str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),'--from-context',str(a.context),'--output',str(context_file)],check=True);context=load(context_file)
    generic=[Path(p)for p in context['generic_lean_path'].split(':')]+[Path(context['compiler']).parent.parent/'lib/lean']
    for r in rows:
        for dep in r['imports']:
            if dep not in by:need(any((p/Path(*dep.split('.')).with_suffix('.olean')).is_file()for p in generic),'unmapped nongeneric import '+dep)
    priors=[];prefix={};discarded=[];failed=[];snapshots={};sidecar_rows=[]
    # Validate every recorded attempt against its own original pinned source map,
    # including the known failed attempt; only successful objects enter prefix.
    for directory_arg in a.prior_run:
        directory=directory_arg.resolve(strict=True);old_manifest=load(directory/'MANIFEST.json');old_sha=sha(directory/'MANIFEST.json');need(old_sha in PRIOR_MANIFESTS,'unknown prior source manifest')
        driver_sha=sha(directory/'driver.executed.py');allowed={BASE_DRIVER,RESUME_V2_DRIVER};need(driver_sha in allowed,'unknown prior compiler driver')
        old_context=load(directory/'validated-context.json');need(old_context['compiler_sha256']==context['compiler_sha256']and old_context['generic_lean_path']==context['generic_lean_path'],'prior compiler/generic pins differ')
        old_by={r['module']:r for r in old_manifest['modules']};need(len(old_by)==len(old_manifest['modules']),'duplicate old source identity')
        priors.append({'directory':str(directory),'manifest_sha256':old_sha,'driver_sha256':driver_sha,'context_sha256':sha(directory/'validated-context.json')})
        for old in old_by.values():
            source=current_module_path(directory,old)
            if source.is_file():need(sha(source)==old['sha256'],'prior source changed '+old['module'])
        for p in sorted(directory.glob('*.COMPILED.json')):
            receipt=load(p);module=receipt['module'];need(module in old_by,'unknown receipt module')
            old=old_by[module];need(receipt['source_sha256']==old['sha256'],'prior receipt source hash differs')
            source=current_module_path(directory,old)
            # v2 resumed compilers explicitly reference the original source tree.
            if not source.is_file():
                command_sources=[Path(x)for x in receipt['command']if x.endswith('.lean')]
                need(len(command_sources)==1,'ambiguous actual compiler source');source=command_sources[0]
            need(sha(source)==old['sha256'],'actual prior compiler source changed')
            tag=module.replace('.','_')
            for extension,key in [('stdout','stdout_sha256'),('stderr','stderr_sha256'),('time','time_sha256')]:need(sha(directory/(tag+'.'+extension))==receipt[key],'prior log changed '+module+' '+extension)
            if receipt['returncode']!=0:
                failed.append({'module':module,'receipt':str(p),'receipt_sha256':sha(p),'returncode':receipt['returncode'],'accepted':False});continue
            relative=Path(*module.split('.')).with_suffix('.olean');obj=directory/'objects'/relative
            need(sha(obj)==receipt['object_sha256'],'prior object changed '+module)
            logs=(directory/(tag+'.stdout')).read_text()+'\n'+(directory/(tag+'.stderr')).read_text();need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',logs,re.I)is None,'prior diagnostic '+module)
            if module not in by or old['sha256']!=by[module]['sha256']:
                discarded.append({'module':module,'reason':'removed or source identity differs in corrected manifest','old_sha256':old['sha256'],'new_sha256':by.get(module,{}).get('sha256')});continue
            need(old['imports']==by[module]['imports'],'same source hash but differing import metadata')
            candidate={'receipt':str(p),'receipt_sha256':sha(p),'compiled':receipt,'object':str(obj),'source':str(source),'source_root':str(source.parents[len(module.split('.'))-1])}
            if module in prefix:need(prefix[module]['compiled']['object_sha256']==receipt['object_sha256'],'conflicting duplicate accepted proof object '+module)
            else:prefix[module]=candidate
        for old in old_by.values():
            module=old['module'];source=current_module_path(directory,old)
            if module in by and old['sha256']==by[module]['sha256']and source.is_file():snapshots.setdefault(module,(source,directory/'sources'/old.get('group','ordinary')))
    need(prefix,'empty accepted prefix')
    changed=True
    while changed:
        changed=False
        for module in list(prefix):
            missing=[x for x in by[module]['imports']if x in by and x not in prefix]
            if missing:discarded.append({'module':module,'reason':'accepted object depends on module absent from corrected valid prefix','dependencies':missing});del prefix[module];changed=True
    correction_sources=a.out/'sources';correction_sources.mkdir()
    for r in rows:
        module=r['module']
        if module in snapshots:continue
        need(not r.get('generated',False),'generated source absent from current-study staged trees '+module)
        source_root=correction_sources/r.get('group','ordinary');source=source_root/Path(*module.split('.')).with_suffix('.lean');source.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(base.original_path(r),source);need(sha(source)==r['sha256'],'corrected source copy differs');snapshots[module]=(source,source_root)
    for r in manifest.get('sidecars',[]):
        relative=Path(r['file']);need(not relative.is_absolute()and'..'not in relative.parts,'CSV traversal')
        candidates=[directory.resolve()/'sources'/r['group']/relative for directory in a.prior_run]
        matches=[p for p in candidates if p.is_file()]
        need(matches,'staged numeric CSV absent '+r['file']);source=matches[0];need(sha(source)==r['sha256'],'staged numeric CSV changed')
        # Compiler source-relative CSV lookup uses the original staged source
        # roots, not a duplicated15GiB data tree in this corrected phase.
        sidecar_rows.append({'group':r['group'],'file':r['file'],'source':str(source),'sha256':r['sha256'],'read_only_reuse':'already regenerated by this study exact same source/data algorithm'})
    for module,(source,_)in snapshots.items():need(sha(source)==by[module]['sha256'],'final source selection differs '+module)
    prefix_file=a.out/'PREFIX_ACCEPTANCE.json';publish(prefix_file,{'status':'VALIDATED_SUCCESSFUL_CURRENT_STUDY_PREFIX_NOT_COMPLETE_PROOF','prior_runs':priors,'modules':prefix,'discarded_changed_identity_or_dependent_objects':discarded,'failed_attempts_preserved_not_accepted':failed,'all_staged_sources_and_CSV_rehashed':True,'numeric_sidecar_rows':sidecar_rows,'older_application_banks_used':False})
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_CORRECTED_SOURCE_BINDINGS_AND_CURRENT_STUDY_PREFIX','valid_prefix':len(prefix),'pending':len(rows)-len(prefix),'failed_attempts_not_accepted':len(failed),'manifest_sha256':a.manifest_sha256});return
    membership=Path('/proc/self/cgroup').read_text().strip().split(':',2);need(len(membership)==3 and membership[0]=='0','owned cgroupv2 required');cg=Path('/sys/fs/cgroup')/membership[2].lstrip('/');need((cg/'memory.max').read_text().strip()==str(300*2**30)and(cg/'memory.swap.max').read_text().strip()=='0','admitted300GiB/noSwap required')
    objects=a.out/'objects';objects.mkdir();done=set(prefix);scheduled=set(prefix);receipts=[];futures={};failures=[];started=time.monotonic()
    for module,r in prefix.items():
        target=objects/Path(*module.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(Path(r['object']),target);need(sha(target)==r['compiled']['object_sha256'],'prefix copy differs')
    environment=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+context['generic_lean_path'])
    def cost(module):
        if module=='W4D24Final':return 64
        if by[module].get('group')=='old-w4-24':return 12
        if module in ['WindowRationalBridge','WindowMaximum','WindowInputBounds','WindowPositiveArea','FapFFTInput','FFTSource','FFTRecursiveSource','FapFFTSource','FapFFTRecursiveSource','WindowSource','PopulationSource','PopulationFFT3RecursiveSource','W4Convert3RecursiveSource']:return 128
        return 24
    def compile_one(module):
        r=by[module];source,source_root=snapshots[module];target=objects/Path(*module.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);need(not target.exists(),'pending compiler must not overwrite accepted object');tag=module.replace('.','_');command=['prlimit','--as=unlimited','--stack=268435456','--',context['compiler'],'-j1','--root='+str(source_root.resolve()),'-o',str(target.resolve()),str(source.resolve())];began=time.monotonic()
        with(a.out/(tag+'.stdout')).open('xb')as out,(a.out/(tag+'.stderr')).open('xb')as err:result=subprocess.run(['/usr/bin/time','-v','-o',str(a.out/(tag+'.time')),*command],cwd=source_root,env=environment,stdout=out,stderr=err)
        logs=(a.out/(tag+'.stdout')).read_text()+'\n'+(a.out/(tag+'.stderr')).read_text();usage=(a.out/(tag+'.time')).read_text();rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',usage);receipt={'module':module,'source_sha256':sha(source),'object_sha256':sha(target)if target.is_file()else None,'returncode':result.returncode,'seconds':time.monotonic()-began,'peak_RSS_KiB':int(rss[1])if rss else None,'command':command,'stdout_sha256':sha(a.out/(tag+'.stdout')),'stderr_sha256':sha(a.out/(tag+'.stderr')),'time_sha256':sha(a.out/(tag+'.time'))};publish(a.out/(tag+'.COMPILED.json'),receipt);need(result.returncode==0 and target.is_file(),'kernel failed '+module);need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',logs,re.I)is None,'kernel diagnostic '+module);need(sha(source)==r['sha256'],'source changed during compile');print('CORRECTED_MODULAR_SOURCE_COLD_KERNEL_RC0 '+module,flush=True);return receipt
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
        root_logs='\n'.join((a.out/(module.replace('.','_')+'.stdout')).read_text()for module in manifest['roots']);need(manifest['audit_marker']in root_logs,'final trust audit absent');need(root_logs.count('POPULATION_AXIOMS ')==13,'root census incomplete');need(root_logs.count('POPULATION_EDGE ')==(7 if'standalone'in manifest['scope'].lower()else 9),'edge census incomplete')
        for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',root_logs,re.S):need(set(x.strip()for x in group.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'},'unapproved axiom')
        events=(cg/'memory.events').read_text();need(re.search(r'^oom_kill [1-9]',events,re.M)is None,'OOM during corrected replay');need(sha(a.manifest)==a.manifest_sha256,'manifest changed');publish(a.out/'RESULT.json',{'status':'PASS_COMPLETE_CORRECTED_MODULAR_SOURCE_COLD_POPULATION_CONE','scope':manifest['scope'],'roots':manifest['roots'],'modules':len(rows),'prior_fresh_modules':len(prefix),'newly_compiled_modules':len(receipts),'workers':a.workers,'older_application_banks_used':False,'single_monolithic_run_claimed':False,'prefix_receipt_sha256':sha(prefix_file),'manifest_sha256':a.manifest_sha256,'driver_sha256':sha(Path(__file__)),'compiler_sha256':context['compiler_sha256'],'seconds_this_phase':time.monotonic()-started,'prior_module_seconds':sum(r['compiled']['seconds']for r in prefix.values()),'new_compiler_seconds':sum(r['seconds']for r in receipts),'kernel_cgroup_peak_bytes':int((cg/'memory.peak').read_text())if(cg/'memory.peak').is_file()else None,'max_individual_compiler_RSS_KiB':max([r['peak_RSS_KiB']or 0 for r in receipts]+[r['compiled']['peak_RSS_KiB']or 0 for r in prefix.values()]),'memory_events':events,'disk_bytes_logical':sum(p.stat().st_size for p in a.out.rglob('*')if p.is_file()),'source_data_algorithm_unchanged':True,'regenerated_this_phase':False,'numeric_sidecars_preserved_from_same_study_regeneration_and_rehashed':True,'rows':receipts});print('PASS_COMPLETE_CORRECTED_MODULAR_SOURCE_COLD_POPULATION_CONE',flush=True)
    except BaseException as error:
        publish(a.out/'FAILURE.json',{'status':'NO_COMPLETE_ACCEPTANCE','error':str(error),'valid_current_study_prefix':len(prefix),'newly_compiled':receipts,'seconds':time.monotonic()-started});raise
if __name__=='__main__':main()

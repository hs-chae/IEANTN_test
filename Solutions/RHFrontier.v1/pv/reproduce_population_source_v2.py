#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Grouped source-cold replay; numerical datasets are regenerated, never proof objects.
The explicit pinned manifest selects standalone or full-envelope mathematical scope.
Run inside an admitted owned physical cgroup. Generic libraries alone may be reused.
"""
import argparse,concurrent.futures,hashlib,json,os,re,shutil,subprocess,sys,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):
    need(p.is_file()and not p.is_symlink(),'missing or aliased input '+str(p))
    return hashlib.sha256(p.read_bytes()).hexdigest()
def load(p):
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'duplicate JSON key '+key);result[key]=value
        return result
    def bad(value):raise ValueError('nonfinite JSON '+value)
    return json.loads(p.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)
def publish(p,value):
    need(not os.path.lexists(p),'fresh receipt required')
    tmp=p.with_name('.'+p.name+'.pending');tmp.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n');os.link(tmp,p);tmp.unlink()
def original_path(row):
    p=Path(row['source']);return p if p.is_absolute()else ROOT/p

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--manifest',type=Path,required=True)
    ap.add_argument('--manifest-sha256',required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=3)
    ap.add_argument('--preflight-only',action='store_true')
    ap.add_argument('--physical',action='store_true',help='also execute four actual new C builds; omit when separately accepted unchanged physical evidence is already preserved')
    a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required');need(1<=a.workers<=12,'one to twelve compiler workers required');need(re.fullmatch('[0-9a-f]{64}',a.manifest_sha256)is not None,'exact full manifest hash required');need(sha(a.manifest)==a.manifest_sha256,'manifest identity changed')
    need(a.manifest_sha256 in {'586ad2dd2184d4dc850307cd3dbab5fa98cb90a7b23183f123295baaf8148dac','99bd448c98355dcd79687167b40398c8309ab7475a843cb1116696da72bc8eb9'},'reviewed corrected manifest required');manifest=load(a.manifest);rows=manifest['modules'];order=manifest['module_order'];by_name={r['module']:r for r in rows};need(len(by_name)==len(rows)and set(order)==set(by_name)and len(order)==len(rows),'exact unique complete module inventory required');need(manifest['roots']and set(manifest['roots'])<=set(order),'final roots absent');groups={r.get('group','ordinary')for r in rows};need(all(re.fullmatch('[A-Za-z0-9_-]+',g)for g in groups),'invalid source group')
    ledger=manifest['resolution_ledger'];need(set(ledger)==set(by_name),'complete explicit source binding ledger required')
    for module,row in by_name.items():
        binding=ledger[module];need(binding['sha256']==row['sha256'],'source binding hash differs')
        distinct={x['sha256']for x in binding['all_candidates']};need(len(distinct)==binding['distinct_source_hashes'],'invalid collision census')
        if len(distinct)>1:need(module=='PopulationSourceFinal'and binding['explicit_reviewed_disambiguation']and row['source']=='Solutions/RH080Next.v1/pv/lean/PopulationSourceFinal.lean','unreviewed logical module ambiguity')
    for row in rows:
        need(re.fullmatch('[A-Za-z0-9_.]+',row['module'])is not None and '..'not in row['module'],'invalid module identity')
        need(re.fullmatch('[0-9a-f]{64}',row['sha256'])is not None,'invalid source hash')
        if not row.get('generated',False):need(sha(original_path(row))==row['sha256'],'current source changed '+row['module'])
    a.out.mkdir(parents=True);shutil.copyfile(a.manifest,a.out/'MANIFEST.json');shutil.copyfile(Path(__file__),a.out/'driver.executed.py');context_path=a.out/'validated-context.json';subprocess.run([sys.executable,'-B',str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),'--from-context',str(a.context),'--output',str(context_path)],check=True);context=load(context_path);generic=[Path(x)for x in context['generic_lean_path'].split(':')];generic.append(Path(context['compiler']).parent.parent/'lib/lean')
    for row in rows:
        for dependency in row['imports']:
            if dependency in by_name:continue
            relative=Path(*dependency.split('.')).with_suffix('.olean');need(any((base/relative).is_file()for base in generic),'unmapped nongeneric dependency '+dependency)
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_SOURCE_IMPORT_INVENTORY_ONLY_NO_PROOF_ACCEPTANCE','modules':len(rows),'roots':manifest['roots'],'manifest_sha256':a.manifest_sha256,'generic_only':True});return
    membership=Path('/proc/self/cgroup').read_text().strip().split(':',2);need(len(membership)==3 and membership[0]=='0','owned cgroupv2 required');cg=Path('/sys/fs/cgroup')/membership[2].lstrip('/');need(int((cg/'memory.max').read_text())>=64*2**30 and(cg/'memory.swap.max').read_text().strip()=='0','admitted owned at-least64GiB/noSwap cgroup required')
    if a.workers>4:need(int((cg/'memory.max').read_text())==300*2**30,'more than4workers requires admitted300GiB/noSwap')
    candidates=a.out/'candidates';candidates.mkdir();generated={};start=time.monotonic()
    for stem,namespace,filename in [('PopulationFFT3Recursive','RHFrontier.PopulationFFT3RecursivePV','population_fft_recursive_v3.c'),('W4Convert3Recursive','RHFrontier.W4Convert3RecursivePV','w4_fft_convert3_recursive.c')]:
        frontend=candidates/(stem+'-frontend');subprocess.run([sys.executable,'-B',str(HERE/'generate_array_frontend.py'),'--source',str(HERE/filename),'--stem',stem,'--namespace',namespace,'--out',str(frontend)],check=True)
        for suffix in ['AST','Source']:need((frontend/(stem+suffix+'.lean')).read_bytes()==(HERE/'lean'/(stem+suffix+'.lean')).read_bytes(),'actual C/source frontend mismatch '+stem+suffix)
    if a.physical:subprocess.run([sys.executable,'-B',str(HERE/'reproduce_c.py'),'--source',str(HERE/'population_fft_recursive_v3.c'),'--out',str(a.out/'physical'),'--expected','1681334247971481155'],check=True)

    if 'population17'in groups:
        input_dir=candidates/'population-input';subprocess.run([sys.executable,'-B',str(HERE/'generate_population_v3.py'),'--out',str(input_dir)],check=True);need(sha(input_dir/'population_fft_recursive_v3.c')==sha(HERE/'population_fft_recursive_v3.c'),'C regeneration differs');generated['population17']=candidates/'population17';subprocess.run([sys.executable,'-B',str(HERE/'produce_population_fft.py'),'--stages','17','--witness',str(input_dir/'witness.json'),'--out',str(generated['population17'])],check=True)
    if 'old-fap17'in groups:
        generated['old-fap17']=candidates/'old-fap17';subprocess.run([sys.executable,'-B',str(ROOT/'Solutions/RH080Next.v1/dual/produce_fft_forest_certificate.py'),'--stages','17','--out',str(generated['old-fap17'])],check=True)
    for recipe in manifest.get('additional_generators',[]):
        group=recipe['group'];need(group in groups and group not in generated,'bad repeated generator group');output=candidates/group;command=[str(x).replace('{ROOT}',str(ROOT)).replace('{OUTPUT}',str(output))for x in recipe['command']];subprocess.run(command,check=True);generated[group]=output
    sources=a.out/'sources';objects=a.out/'objects';sources.mkdir();objects.mkdir();snapshots={}
    for row in rows:
        module=row['module'];group=row.get('group','ordinary');source_root=sources/group;relative=Path(*module.split('.')).with_suffix('.lean');snapshot=source_root/relative;snapshot.parent.mkdir(parents=True,exist_ok=True)
        original=(generated[group]/relative.name)if row.get('generated',False)else original_path(row);need(sha(original)==row['sha256'],'regenerated/current source identity differs '+module);shutil.copyfile(original,snapshot);snapshots[module]=(snapshot,source_root)
    for row in manifest.get('sidecars',[]):
        group=row['group'];relative=Path(row['file']);need(not relative.is_absolute()and '..'not in relative.parts,'sidecar traversal');original=(generated[group]/relative)if group in generated else original_path(row);need(sha(original)==row['sha256'],'numerical sidecar changed '+str(relative));target=sources/group/relative;target.parent.mkdir(parents=True,exist_ok=True)
        if target.exists():need(sha(target)==row['sha256'],'sidecar group collision')
        else:shutil.copyfile(original,target)
    environment=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+context['generic_lean_path']);receipts=[];done=set();scheduled=set();future_names={};failures=[]
    def estimated_gib(module):
        if module=='W4D24Final':return 64
        if by_name[module].get('group')=='old-w4-24':return 12
        if module in ['WindowRationalBridge','WindowMaximum','WindowInputBounds','WindowPositiveArea','FapFFTInput','FFTSource','FFTRecursiveSource','FapFFTSource','FapFFTRecursiveSource','WindowSource','PopulationSource','PopulationFFT3RecursiveSource','W4Convert3RecursiveSource']:return 128
        return 24
    def compile_one(module):
        row=by_name[module];snapshot,source_root=snapshots[module];target=objects/Path(*module.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True);tag=module.replace('.','_');command=['prlimit','--as=unlimited','--stack=268435456','--',context['compiler'],'-j1','--root='+str(source_root.resolve()),'-o',str(target.resolve()),str(snapshot.resolve())];began=time.monotonic()
        with(a.out/(tag+'.stdout')).open('xb')as out,(a.out/(tag+'.stderr')).open('xb')as err:result=subprocess.run(['/usr/bin/time','-v','-o',str(a.out/(tag+'.time')),*command],cwd=source_root,env=environment,stdout=out,stderr=err)
        logs=(a.out/(tag+'.stdout')).read_text()+'\n'+(a.out/(tag+'.stderr')).read_text();usage=(a.out/(tag+'.time')).read_text();rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',usage);receipt={'module':module,'source_sha256':sha(snapshot),'object_sha256':sha(target)if target.is_file()else None,'returncode':result.returncode,'seconds':time.monotonic()-began,'peak_RSS_KiB':int(rss[1])if rss else None,'command':command,'stdout_sha256':sha(a.out/(tag+'.stdout')),'stderr_sha256':sha(a.out/(tag+'.stderr')),'time_sha256':sha(a.out/(tag+'.time'))};publish(a.out/(tag+'.COMPILED.json'),receipt);need(result.returncode==0 and target.is_file(),'kernel compiler failed '+module);need(re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',logs,re.I)is None,'kernel diagnostic '+module);need(sha(snapshot)==row['sha256'],'source changed during compiler '+module);print('POPULATION_SOURCE_COLD_KERNEL_RC0 '+module,flush=True);return receipt
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers)as pool:
            while len(done)<len(rows):
                reserved=sum(estimated_gib(module)for module in future_names.values())
                for module in order:
                    if len(future_names)>=a.workers:break
                    if module in scheduled or reserved+estimated_gib(module)>240:continue
                    if not all(dep not in by_name or dep in done for dep in by_name[module]['imports']):continue
                    future_names[pool.submit(compile_one,module)]=module;scheduled.add(module);reserved+=estimated_gib(module)
                need(future_names,'cyclic or stalled source import graph');finished,_=concurrent.futures.wait(future_names,return_when=concurrent.futures.FIRST_COMPLETED)
                for future in finished:
                    module=future_names.pop(future)
                    try:receipt=future.result();receipts.append(receipt);done.add(module)
                    except BaseException as error:failures.append({'module':module,'error':str(error)})
                need(not failures,'module failures '+str(failures))
        root_logs='\n'.join((a.out/(module.replace('.','_')+'.stdout')).read_text()for module in manifest['roots']);need(manifest['audit_marker']in root_logs,'final typed trust audit marker absent');need(root_logs.count('POPULATION_AXIOMS ')==13,'incomplete final root axiom census');need(root_logs.count('POPULATION_EDGE ')==(7 if 'standalone'in manifest['scope'].lower()else 9),'incomplete final proof-edge census')
        for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',root_logs,re.S):need(set(x.strip()for x in group.split(',')if x.strip())<={'propext','Classical.choice','Quot.sound'},'unapproved final proof axiom')
        need(sha(a.manifest)==a.manifest_sha256,'manifest changed');events=(cg/'memory.events').read_text();need(re.search(r'^oom_kill [1-9]',events,re.M)is None,'OOM in replay');disk=sum(p.stat().st_size for p in a.out.rglob('*')if p.is_file());publish(a.out/'RESULT.json',{'status':'PASS_COMPLETE_SELECTED_POPULATION_SOURCE_COLD_PROOF_CONE','scope':manifest['scope'],'roots':manifest['roots'],'modules':len(receipts),'workers':a.workers,'application_objects_reused':False,'actual_C_frontends_regenerated_and_compared':True,'physical_C_executed_in_this_run':a.physical,'all_numeric_sidecars_regenerated':all(r['group']in generated for r in manifest.get('sidecars',[])),'seconds':time.monotonic()-start,'manifest_sha256':a.manifest_sha256,'driver_sha256':sha(Path(__file__)),'compiler_sha256':context['compiler_sha256'],'context_sha256':sha(context_path),'actual_kernel_cgroup_peak_bytes':int((cg/'memory.peak').read_text())if(cg/'memory.peak').is_file()else None,'max_individual_compiler_RSS_KiB':max(r['peak_RSS_KiB']or 0 for r in receipts),'memory_events':events,'disk_bytes':disk,'rows':receipts});print('PASS_COMPLETE_SELECTED_POPULATION_SOURCE_COLD_PROOF_CONE',flush=True)
    except BaseException as error:
        publish(a.out/'FAILURE.json',{'status':'NO_COMPLETE_ACCEPTANCE','scope':manifest['scope'],'error':str(error),'seconds':time.monotonic()-start,'completed':receipts,'failures':failures});raise
if __name__=='__main__':main()

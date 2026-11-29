#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Fresh source-only replay of the frozen final mathematics; no application cache."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PIN='d624ae3bde3127452f5ff9d97ffc0e739d3c3e1a7230e16d02bdd4a2101187db'

def need(ok,message):
    if not ok:raise ValueError(message)

def sha(path):
    h=hashlib.sha256()
    with path.open('rb')as stream:
        for block in iter(lambda:stream.read(4*1024*1024),b''):h.update(block)
    return h.hexdigest()

def load(path):
    def pairs(items):
        result={}
        for k,v in items:
            need(k not in result,'duplicate JSON key '+k);result[k]=v
        return result
    def invalid(value):raise ValueError('nonfinite JSON '+value)
    result=json.loads(path.read_bytes(),object_pairs_hook=pairs,parse_constant=invalid)
    need(isinstance(result,dict),'JSON object required');return result

def publish(path,value):
    need(not os.path.lexists(path),'refusing receipt overwrite')
    temporary=path.with_suffix(path.suffix+'.pending')
    with temporary.open('x')as stream:
        json.dump(value,stream,indent=2,allow_nan=False);stream.write('\n')
        stream.flush();os.fsync(stream.fileno())
    try:os.link(temporary,path)
    finally:temporary.unlink()

def relative(root,value):
    p=Path(value);need(not p.is_absolute()and '..'not in p.parts,'source path traversal')
    return root/p


def recover_prefix(prior,manifest,ctx,rows,scope):
    prior=prior.resolve(strict=True)
    need(sha(prior/'driver.executed.py')==sha(Path(__file__)),
         'resume coordinator version differs')
    need(sha(prior/'SOURCES.json')==sha(manifest)==PIN,'resume source graph differs')
    oldctx=load(prior/'validated-context.json')
    need(oldctx['compiler_sha256']==ctx['compiler_sha256'] and
         oldctx['generic_dependencies']==ctx['generic_dependencies'] and
         oldctx['generic_lean_path']==ctx['generic_lean_path'] and
         Path(oldctx['compiler']).resolve()==Path(ctx['compiler']).resolve(),
         'actual resume compiler/generic context differs')
    candidates={}
    prefixfile=prior/'PREFIX_ACCEPTANCE.json'
    if prefixfile.exists():
        previous=load(prefixfile)
        need(previous['source_manifest_sha256']==PIN,'prefix manifest differs')
        candidates.update(previous['modules'])
    for receipt in (prior/'logs').glob('*.receipt.json'):
        r=load(receipt);n=r['module']
        need(n in rows and n not in candidates,'duplicate or unknown prior module')
        if r['returncode']!=0:continue
        candidates[n]={'receipt':str(receipt),'receipt_sha256':sha(receipt),'compiled':r,
            'object':str(prior/'objects'/Path(*n.split('.')).with_suffix('.olean')),
            'source':r['command'][-1]}
    valid={}
    visiting=set()
    def visit(n):
        if n in valid:return True
        if n not in candidates:return False
        need(n not in visiting,'resume import cycle');visiting.add(n)
        r=candidates[n];p=load(Path(r['receipt']));need(sha(Path(r['receipt']))==r['receipt_sha256'] and
            p==r['compiled'] and p['returncode']==0,'prior compiler receipt differs '+n)
        need(p['source_sha256']==rows[n]['source_sha256'] and
             sha(Path(r['source']))==rows[n]['source_sha256'],'prior compiled source differs '+n)
        source=Path(r['source']);observed=[]
        command=p['command']
        need(command[0]==ctx['compiler'] and command[1:3]==['-j1','-DElab.async=false']
             and command[-1]==str(source.resolve()) and command[-3]=='-o'
             and Path(command[-2]).resolve()==Path(r['object']).resolve(),
             'prior actual compiler command differs '+n)
        for line in source.read_text().splitlines():
            m=re.match(r'^import\s+(.+)',line)
            if m:observed+=m[1].split('--',1)[0].split()
        need(observed==rows[n]['imports'],'resume recursive source imports differ '+n)
        need(sha(Path(r['object']))==p['object_sha256'],'prior proof object differs '+n)
        tag=n.replace('.','_');logs=Path(r['receipt']).parent
        for ext in ['stdout','stderr','time']:
            need(sha(logs/(tag+'.'+ext))==p[ext+'_sha256'],'prior compiler log differs '+n)
        text=(logs/(tag+'.stdout')).read_text()+'\n'+(logs/(tag+'.stderr')).read_text()
        need(re.search(r'(?m)(?:^|:\d+:\d+: )error:|PANIC|sorryAx',text)is None,
             'prior kernel diagnostic '+n)
        okay=all(visit(dep)for dep in rows[n]['imports']if dep in rows)
        visiting.remove(n)
        if okay:valid[n]=r
        return okay
    for n in scope:visit(n)
    # Validate numerical sidecars at every actual original compile source root,
    # including roots inherited across earlier checkpoint epochs.
    sidecars=load(manifest)['sidecars']
    compile_roots={}
    for n,r in valid.items():
        group=rows[n]['group']
        if group=='ordinary':continue
        actual=Path(r['source']).resolve()
        root=actual.parents[len(n.split('.'))-1]
        compile_roots.setdefault(group,set()).add(root)
    for row in sidecars:
        for root in compile_roots.get(row['group'],set()):
            need(sha(relative(root,row['file']))==row['sha256'],
                 'actual prior numerical sidecar differs '+row['file'])
    return valid

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository',type=Path,required=True)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--population-sources',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--workers',type=int,default=4)
    ap.add_argument('--root',action='append',default=[],help='bounded subset; never reports full acceptance')
    ap.add_argument('--preflight-only',action='store_true')
    ap.add_argument('--resume-from',type=Path)
    ap.add_argument('--checkpoint-after',type=int) # optional explicit compiler-boundary checkpoint
    a=ap.parse_args();need(1<=a.workers<=24,'one to twenty-four workers')
    need(a.checkpoint_after is None or a.checkpoint_after>=1,'positive checkpoint count required')
    need(not os.path.lexists(a.out),'fresh experiment-owned output required')
    repo=a.repository.resolve(strict=True);manifest=Path(__file__).with_name('SOURCES.json')
    need(sha(manifest)==PIN,'locked final source manifest changed');m=load(manifest)
    need(m['schema']=='RH_FRONTIER_FROZEN_CURRENT_MATH_SOURCE_REPLAY_V1','manifest schema')
    need(sha(relative(repo,m['lakefile']))==m['lakefile_sha256'],'frozen Lake registration changed')
    rows={r['module']:r for r in m['modules']};need(len(rows)==len(m['modules']),'logical module collision')
    roots=a.root or [r['module']for r in m['registered_roots']]
    need(roots and set(roots)<=set(rows),'unknown requested root');scope=set()
    def visit(n):
        if n in scope:return
        scope.add(n)
        for dep in rows[n]['imports']:
            if dep in rows:visit(dep)
    for n in roots:visit(n)
    order=[n for n in m['module_order']if n in scope]
    need(set(order)==scope and len(order)==len(scope),'source order incomplete')
    source={}
    # A clean checkout intentionally does not track eleven generated D30 frontends.
    if set(order)&{'Psi2Log','Psi2Model','Psi2Endpoint','Psi2Syntax','Psi2Run','Psi2Trace','Psi2Certificate'}:
        generator=repo/'Solutions/RHFrontier.v1/pv/d30/prepare_lake.py'
        need(sha(generator)=='c16c39b90ae75fcae59e7694d6142522d103422539426c52ed6ad887c811f86e','D30 source generator changed')
        subprocess.run([sys.executable,'-I','-B',str(generator)],check=True)
    for n in order:
        r=rows[n]
        if 'repository_source'in r:p=relative(repo,r['repository_source'])
        else:
            need(a.population_sources is not None,'regenerate population source/CSV groups first')
            p=relative(a.population_sources,r['population_generated_source'])
        need(p.is_file()and sha(p)==r['source_sha256'],'source identity differs '+n);source[n]=p
    groups={rows[n]['group']for n in scope if rows[n]['group']!='ordinary'}
    sidecars=[r for r in m['sidecars']if r['group']in groups]
    for r in sidecars:
        p=relative(a.population_sources, str(Path(r['group'])/r['file']))
        need(p.is_file()and sha(p)==r['sha256'],'regenerated numerical sidecar differs '+r['file'])
    a.out.mkdir(parents=True);shutil.copyfile(manifest,a.out/'SOURCES.json')
    shutil.copyfile(Path(__file__),a.out/'driver.executed.py')
    context=a.out/'validated-context.json'
    subprocess.run([sys.executable,'-B',str(repo/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),
        '--from-context',str(a.context),'--output',str(context)],check=True)
    ctx=load(context);compiler=Path(ctx['compiler']);need(sha(compiler)==m['compiler_sha256'],'compiler differs')
    generic=[Path(p)for p in ctx['generic_lean_path'].split(':')]
    generic.append(compiler.parent.parent/'lib/lean')
    for n in order:
        for dep in rows[n]['imports']:
            if dep not in rows:
                suffix=Path(*dep.split('.')).with_suffix('.olean')
                need(any((p/suffix).is_file()for p in generic),'unresolved nongeneric import '+dep)
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE','modules':len(scope),
            'roots':roots,'full_scope':not a.root,'application_objects_used':False,'manifest_sha256':PIN})
        print('PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE');return
    membership=Path('/proc/self/cgroup').read_text().strip().split(':',2)
    need(len(membership)==3 and membership[0]=='0','owned cgroup v2 required')
    cg=Path('/sys/fs/cgroup')/membership[2].lstrip('/')
    maximum=(cg/'memory.max').read_text().strip()
    need(maximum!='max'and(cg/'memory.swap.max').read_text().strip()=='0','bounded noSwap cgroup required')
    need(int(maximum)>=(64 if a.root else 300)*2**30,'insufficient admitted source-proof memory')
    need(int(maximum)<=300*2**30,'resource authorization ceiling exceeded')
    objects=a.out/'objects';objects.mkdir();snapshots=a.out/'sources';snapshots.mkdir();paths={}
    def snapshot_file(original,target,relative_snapshot,expected):
        target.parent.mkdir(parents=True,exist_ok=True)
        prior=(a.resume_from/'sources'/relative_snapshot) if a.resume_from else None
        if prior is not None and prior.is_file():
            need(sha(prior)==expected,'prior source/data snapshot changed')
            os.link(prior,target)
        else:
            shutil.copyfile(original,target)
        need(sha(target)==expected,'source/data snapshot copy differs')
    for n in order:
        r=rows[n];rel=Path(*n.split('.')).with_suffix('.lean')
        base=snapshots/r['group'];target=base/rel
        snapshot_file(source[n],target,Path(r['group'])/rel,r['source_sha256'])
        paths[n]=(base,target)
    for r in sidecars:
        target=relative(snapshots/ r['group'],r['file']);target.parent.mkdir(parents=True,exist_ok=True)
        snapshot_file(relative(a.population_sources,str(Path(r['group'])/r['file'])),target,
                      Path(r['group'])/r['file'],r['sha256'])
    publish(a.out/'SOURCE_SNAPSHOT_COMPLETE.json',{'status':'SOURCE_DATA_SNAPSHOTS_HASH_CHECKED_NO_PROOF_ACCEPTANCE',
        'source_modules':len(scope),'numerical_sidecars':len(sidecars),
        'prior_same_graph_snapshots_hardlinked_only_after_hash_check':a.resume_from is not None})
    env=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+ctx['generic_lean_path'])
    logs=a.out/'logs';logs.mkdir();started=time.monotonic();done=set();pending=set(order);active={};receipts=[]
    prefix={}
    if a.resume_from is not None:
        prefix=recover_prefix(a.resume_from,manifest,ctx,rows,scope)
        for n,r in prefix.items():
            target=objects/Path(*n.split('.')).with_suffix('.olean')
            target.parent.mkdir(parents=True,exist_ok=True)
            os.link(Path(r['object']),target)
            need(sha(target)==r['compiled']['object_sha256'],'accepted prefix hardlink differs')
        done.update(prefix);pending.difference_update(prefix)
    publish(a.out/'PREFIX_ACCEPTANCE.json',{'status':'VALIDATED_SAME_GRAPH_SOURCE_CONTEXT_PREFIX_NOT_COMPLETE_ACCEPTANCE','modules':prefix,'source_manifest_sha256':PIN,'older_predecessor_application_cache_permitted':False})
    def weight(n):
        if n in ['FinitePsiSourceExecution','FinitePsiEndpointNumerics']:return 210
        if n in ['WindowRationalBridge','WindowMaximum','WindowInputBounds','WindowPositiveArea',
                 'FapFFTInput','FFTSource','FFTRecursiveSource','FapFFTSource','FapFFTRecursiveSource',
                 'WindowSource','PopulationSource','PopulationFFT3RecursiveSource','W4Convert3RecursiveSource']:
            return 128
        if n=='W4D24Final':return 64
        if re.fullmatch(r'W4D24N2[0-4]G[0-9]+',n):return 128
        if rows[n]['group']=='old-w4-24':return 12
        return 24
    def compile_one(n):
        base,sourcefile=paths[n];obj=objects/Path(*n.split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True,exist_ok=True);tag=n.replace('.','_')
        stdout=logs/(tag+'.stdout');stderr=logs/(tag+'.stderr');timing=logs/(tag+'.time')
        command=[str(compiler),'-j1','-DElab.async=false','--root='+str(base.resolve()),
                 '-o',str(obj.resolve()),str(sourcefile.resolve())];stamp=time.monotonic()
        with stdout.open('xb')as out,stderr.open('xb')as err:
            result=subprocess.run(['/usr/bin/time','-v','-o',str(timing),*command],cwd=base,
                                  env=env,stdout=out,stderr=err)
        text=stdout.read_text()+'\n'+stderr.read_text()
        row={'module':n,'returncode':result.returncode,'command':command,
             'seconds':time.monotonic()-stamp,'source_sha256':sha(sourcefile),
             'object_sha256':sha(obj)if obj.is_file()else None,'stdout_sha256':sha(stdout),
             'stderr_sha256':sha(stderr),'time_sha256':sha(timing)}
        publish(logs/(tag+'.receipt.json'),row)
        need(result.returncode==0 and obj.is_file(),'kernel compiler failure '+n)
        need(re.search(r'(?m)(?:^|:\d+:\d+: )error:|PANIC|sorryAx',text)is None,'kernel diagnostic '+n)
        need(sha(sourcefile)==rows[n]['source_sha256'],'source changed '+n)
        print('FINAL_CURRENT_MATH_SOURCE_KERNEL_RC0 '+n,flush=True);return row
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=a.workers)as pool:
            while pending or active:
                if a.checkpoint_after is not None and len(receipts)>=a.checkpoint_after and not active:
                    break
                reserved=sum(weight(n)for n in active.values())
                for n in order:
                    if len(active)>=a.workers:break
                    if a.checkpoint_after is not None and len(receipts)+len(active)>=a.checkpoint_after:continue
                    if n not in pending or reserved+weight(n)>min(240,int(maximum)//2**30):continue
                    if not all(dep not in rows or dep in done for dep in rows[n]['imports']):continue
                    pending.remove(n);active[pool.submit(compile_one,n)]=n;reserved+=weight(n)
                need(active,'stalled source graph or insufficient admitted workload cap')
                finished,_=concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)
                for future in finished:
                    n=active.pop(future);receipts.append(future.result());done.add(n)
        if pending:
            publish(a.out/'CHECKPOINT.json',{'status':'INTENTIONAL_COMPILER_BOUNDARY_CHECKPOINT_NO_COMPLETE_ACCEPTANCE','completed_modules':len(done),'pending_modules':len(pending),'new_compiled':len(receipts),'source_manifest_sha256':PIN})
            print('INTENTIONAL_COMPILER_BOUNDARY_CHECKPOINT_NO_COMPLETE_ACCEPTANCE');return
        for n in order:need(sha(source[n])==rows[n]['source_sha256'],'original source changed '+n)
        need(sha(relative(repo,m['lakefile']))==m['lakefile_sha256'],'Lake changed during proof replay')
        events=(cg/'memory.events').read_text()
        need(re.search(r'^oom_kill [1-9]',events,re.M)is None,'OOM event in proof replay')
        publish(a.out/'RESULT.json',{'status':('PASS_SCOPED_MODULAR_SAME_GRAPH_SOURCE_REPLAY'if prefix else 'PASS_SCOPED_FRESH_CURRENT_MATH_SOURCE_REPLAY')if a.root else
            ('PASS_ALL_REGISTERED_MODULAR_SAME_GRAPH_SOURCE_REPLAY'if prefix else 'PASS_ALL_FROZEN_REGISTERED_CURRENT_MATH_SOURCE_REPLAY'),'modules':len(done),'roots':roots,
            'full_scope':not a.root,'seconds':time.monotonic()-started,'rows':receipts,
            'validated_prior_modules':len(prefix),'single_uninterrupted_replay_claimed':not bool(prefix),
            'prefix_acceptance_sha256':sha(a.out/'PREFIX_ACCEPTANCE.json'),
            'manifest_sha256':PIN,'compiler_sha256':sha(compiler),'application_objects_used':bool(prefix),
            'application_objects_from_exact_current_replay_graph_only':True,
            'memory_events':events,'actual_kernel_cgroup_peak_bytes':int((cg/'memory.peak').read_text())
            if(cg/'memory.peak').is_file()else None,
            'source_claim_census_completion_claimed':False,'numerical_source_execution_receipts':
            'Preserve the separately reproduced actual C/source-correspondence/execution receipts; this is the final mathematical source replay.'})
    except BaseException as error:
        publish(a.out/'FAILURE.json',{'status':'NO_COMPLETE_ACCEPTANCE','error':str(error),
            'compiled':len(done),'rows':receipts});raise
if __name__=='__main__':main()

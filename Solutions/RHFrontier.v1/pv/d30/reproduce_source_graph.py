#!/usr/bin/env python3
"""Rebuild all D30 application proofs from source in an offline worker.

Only generic pinned Lean libraries are reused. Original numerical code, input,
all120 exact checked-source declarations and all mathematical statements are
unchanged. Original exposure censoring is immutable; this is posthoc completion.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

HEADER = '''/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN RH frontier independent verification
-/
'''
GENERIC = ['mathlib','plausible','LeanSearchClient','importGraph',
           'proofwidgets','aesop','Qq','batteries']

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    def pairs(rows):
        out={}
        for key,value in rows:
            need(key not in out, 'duplicate JSON key: '+key)
            out[key]=value
        return out
    def bad(value):
        raise ValueError('nonfinite JSON value: '+value)
    return json.loads(path.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)

def save(path, value):
    tmp=path.with_suffix(path.suffix+'.tmp')
    tmp.write_text(json.dumps(value,indent=2)+'\n')
    os.replace(tmp,path)

def replace_one(text, before, after):
    need(text.count(before)==1,'coordinator transformation does not match frozen source')
    return text.replace(before,after)

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--inputs',type=Path,required=True)
    ap.add_argument('--inputs-sha256',required=True)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--context-sha256',required=True)
    ap.add_argument('--executor',type=Path,required=True)
    ap.add_argument('--executor-sha256',required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--preflight',action='store_true')
    ap.add_argument('--prepare-only',action='store_true')
    a=ap.parse_args()
    need(not (a.preflight and a.prepare_only),'choose only one preparation mode')
    need(not a.out.exists(),'fresh output required')
    manifest=a.inputs/'INPUTS.json'
    need(sha(manifest)==a.inputs_sha256,'input manifest changed')
    need(sha(a.context)==a.context_sha256,'generic context changed')
    need(sha(a.executor)==a.executor_sha256,'sandbox executor changed')
    inputs=load(manifest);ctx=load(a.context)
    compiler=Path(ctx['compiler'])
    need(sha(compiler)==ctx['compiler_sha256'],'pinned compiler changed')
    need(len(ctx['generic_lean_path'].split(':'))==8,'exact8 generic libraries required')
    need(len(inputs['files'])==32,'exact32 input capsule files required')
    seen=set()
    for row in inputs['files']:
        rel=Path(row['path'])
        need(not rel.is_absolute() and '..'not in rel.parts,'unsafe input path')
        need(row['path']not in seen,'duplicate input path')
        seen.add(row['path'])
        need(sha(a.inputs/rel)==row['sha256'],'input changed: '+row['path'])
    helpers=inputs['helper_order'];foundation=inputs['foundation_order']
    need(len(helpers)==12 and len(set(helpers))==12,'exact12 generic application helpers')
    need(foundation==['Psi2Log','Psi2Model','Psi2Endpoint','Psi2Syntax','Psi2Run','Psi2Trace'],
         'fixed foundation order changed')
    selected=load(a.inputs/'coordinator/ORIGINAL_SELECTED_MANIFEST.json')
    need(selected['source_first_PV_acceptance']is False,'original primary status changed')
    original=(a.inputs/'selected/Psi2Certificate.lean').read_text()
    start=original.index('theorem b2 :');end=original.index('theorem all_cells')
    leaves=[s for s in original[start:end].splitlines(keepends=True)if s.strip()]
    need(len(leaves)==120 and all(re.fullmatch(r'theorem b\d+ : chunk \d+ \d+ \d+ '
         r'\(\d+,\d+\) = some \(\d+,\d+\) := by decide \+kernel\n?',x)for x in leaves),
         'exact fixed original120 source-execution leaves required')
    a.out.mkdir(parents=True)
    sources=a.out/'source';sources.mkdir()
    objects=a.out/'objects';objects.mkdir()
    logs=a.out/'logs';logs.mkdir()
    coord=a.out/'coordinator';coord.mkdir()
    shutil.copyfile(Path(__file__),a.out/'coordinator.executed.py')
    shutil.copyfile(manifest,a.out/'INPUTS.executed.json')
    for row in inputs['files']:
        if row.get('module')in helpers:
            rel=Path(*row['module'].split('.')).with_suffix('.lean')
        elif row['path'].startswith('selected/'):
            rel=Path(row['path']).name
        elif row.get('module')in ['D30EfficientAuditV2','D30SyntaxRegression']:
            rel=row['module']+'.lean'
        else:
            continue
        dest=sources/rel;dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes((a.inputs/row['path']).read_bytes())
    shards=['D30Psi2Shard'+str(i)for i in range(4)]
    generated=[]
    for i,name in enumerate(shards):
        text=HEADER+original[:start]+''.join(leaves[i::4])+'end Psi2.Verified\n'
        f=sources/(name+'.lean');f.write_text(text)
        need([x for x in text.splitlines(keepends=True)if x.startswith('theorem b')]
             ==leaves[i::4],'fixed source leaf changed')
        generated.append({'module':name,'source_sha256':sha(f),
                          'exact_fixed_leaf_names':re.findall(r'theorem (b\d+) :',text)})
    joined=HEADER+''.join('import '+n+'\n'for n in shards)
    joined+=original[original.index('set_option'):start]+original[end:]
    (sources/'Psi2Certificate.lean').write_text(joined)
    # Preserve the exact source-first target and distinguish optional pure-model
    # results. Explicit argument names avoid mistaking casts for theorem binders.
    arguments={'Psi2.log_spec':['n','hn','hN'],
               'Psi2.real_bound':['cells','hx','hX'],
               'Psi2.Source.correspond':[],
               'Psi2.Verified.actual_source_and_bound':[],
               'Psi2.Verified.source_log_spec':['n','hn','hN'],
               'Psi2.Audit.kernel_tight_bound':['hx','hX'],
               'Psi2.Audit.lower_obstruction':[]}
    need({r['declaration']for r in selected['roots']}==set(arguments),
         'selected mathematical roots changed')
    audit=HEADER+'''import Psi2Certificate
import Psi2LogSource
import Psi2Audit
import Lean
set_option autoImplicit false
open GoldbachDirect Psi2 Psi2.Source Psi2.Run Psi2.Audit RH080Next.ScalarHost Real
'''
    for row in selected['roots']:
        body=re.sub(r'^theorem\s+\w+','example',row['written_type_excluding_section_variables'])
        audit+='\n'+body+' := '+row['declaration']+' '+' '.join(arguments[row['declaration']])+'\n'
    rootnames=', '.join('``'+r['declaration']for r in selected['roots'])
    audit+='''
open Lean in
run_cmd do
  for root in #['''+rootnames+'''] do
    let axioms ← Lean.collectAxioms root
    unless axioms.all (#[`propext,`Classical.choice,`Quot.sound].contains) do
      throwError m!"Unapproved selected D30 root {root} = {axioms}"
    logInfo m!"D30_EXACT_SELECTED_ROOT {root} = {axioms}"
  logInfo "D30_ALL7_EXACT_SELECTED_ROOTS_STD3_PASS"
'''
    (sources/'D30OptionalAudit.lean').write_text(audit)
    worker=(a.inputs/'coordinator/baseline_worker.py').read_text()
    worker=replace_one(worker,"cmd=['/bin/lean','-j1','-DElab.async=false','--root='+str(pathlib.Path(source).parent),'-o','/work/objects/'+name+'.olean',source]",
        "target=pathlib.Path('/work/objects')/pathlib.Path(*name.split('.')).with_suffix('.olean')\n target.parent.mkdir(parents=True,exist_ok=True)\n cmd=['/opt/lean/bin/lean','-j1','-DElab.async=false','--root=/work/submission','-o',str(target),source]")
    worker=replace_one(worker,'r=subprocess.run(cmd,stdout=out,stderr=err)',
        "r=subprocess.run(['/review-bin/time','-v','-o',str(OUT/(name+'.time')),*cmd],stdout=out,stderr=err)")
    worker=replace_one(worker,"obj=pathlib.Path('/work/objects')/(name+'.olean')",'obj=target')
    worker=replace_one(worker,"for name in FOUNDATION:compile(name,'/work/submission/'+name+'.lean')",
        "for name in HELPERS:compile(name,'/work/submission/'+name.replace('.','/')+'.lean')\nfor name in FOUNDATION:compile(name,'/work/submission/'+name+'.lean')")
    worker=worker.replace("'/coordinator/'+name+'.lean'","'/work/submission/'+name+'.lean'")
    worker=replace_one(worker,"compile('Psi2Certificate','/coordinator/Psi2Certificate.lean')",
                       "compile('Psi2Certificate','/work/submission/Psi2Certificate.lean')")
    worker=replace_one(worker,"compile('D30IndependentAudit','/coordinator/D30IndependentAudit.lean')",
        "compile('D30EfficientAuditV2','/work/submission/D30EfficientAuditV2.lean')\ncompile('D30SyntaxRegression','/work/submission/D30SyntaxRegression.lean')\nfor name in ['Psi2LogSource','Psi2Audit','D30OptionalAudit']:compile(name,'/work/submission/'+name+'.lean')")
    worker='HELPERS='+repr(helpers)+'\n'+worker
    (coord/'cold_worker.py').write_text(worker)
    save(a.out/'SOURCE_PROOF_PACKAGING.json',{
        'fixed_original_leaves':120,'original_source_steps':11999,
        'normalized_floor_cells':11900,'shards':generated,
        'all_original_source_math_and_parameters_unchanged':True,
        'old_application_objects_imported':False,
        'original_exposure_outcome_unchanged':True})
    if a.preflight:
        save(a.out/'RESULT.json',{'status':'PASS_D30_SOURCECOLD_PREFLIGHT_ONLY',
            'inputs_sha256':a.inputs_sha256,'old_application_objects_imported':False})
        print('PASS_D30_SOURCECOLD_PREFLIGHT_ONLY')
        return
    base=load(a.inputs/'coordinator/ORIGINAL_EXECUTOR_SPEC.json')
    generic_sources=dict(zip(GENERIC,ctx['generic_lean_path'].split(':')))
    entries=[]
    for entry in base['entries']:
        path=entry['path']
        if path in ['/task','/bin/codex','/representation','/source_pv','/corpus/literature','/bin/lean',
                    '/usr/lib/python3/dist-packages/mpmath',
                    '/usr/lib/python3/dist-packages/sympy']:
            continue
        if path.startswith('/generic/source/'):
            continue
        if path.startswith('/generic/lib/'):
            entry=dict(entry,source=generic_sources[path.rsplit('/',1)[-1]])
        if path=='/opt/lean':
            entry=dict(entry,source=str(compiler.parent.parent))
        entries.append(entry)
    entries += [
        {'kind':'ro','path':'/work/submission','source':str(sources.resolve())},
        {'kind':'rw','path':'/work/objects','source':str(objects.resolve())},
        {'kind':'ro','path':'/coordinator','source':str(coord.resolve())},
        {'kind':'rw','path':'/review-logs','source':str(logs.resolve())},
        {'kind':'ro','path':'/review-bin/time','source':'/usr/bin/time'}]
    (a.out/'executor-root').mkdir()
    base.update(root=str(a.out/'executor-root'),cwd='/work/submission',
                uid=os.getuid(),gid=os.getgid(),entries=entries,
                command=['/usr/bin/python3.10','-I','-B','/coordinator/cold_worker.py'])
    base['env']['LEAN_PATH']='/work/objects:'+':'.join('/generic/lib/'+n for n in GENERIC)
    need(base['network']=='offline','network isolation required')
    spec=a.out/'EXECUTOR_SPEC.json';save(spec,base)
    if a.prepare_only:
        save(a.out/'RESULT.json',{'status':'PREPARED_SOURCE_AND_OFFLINE_SPEC_NO_PROOF_ACCEPTANCE',
             'inputs_sha256':a.inputs_sha256,'old_application_objects_imported':False})
        print('PREPARED_SOURCE_AND_OFFLINE_SPEC_NO_PROOF_ACCEPTANCE')
        return
    command=['unshare','--user','--map-root-user','--mount','--propagation','private',
             '--','/usr/bin/python3.10','-I','-B',str(a.executor),str(spec)]
    t=time.monotonic()
    with(a.out/'executor.stdout').open('wb')as out,(a.out/'executor.stderr').open('wb')as err:
        run=subprocess.run(['/usr/bin/time','-v','-o',str(a.out/'executor.time'),*command],
                           stdout=out,stderr=err)
    result={'status':'D30_SOURCE_COLD_REPLAY_FAILED_NO_ACCEPTANCE',
            'returncode':run.returncode,'seconds':time.monotonic()-t,
            'inputs_sha256':a.inputs_sha256,'generic_context_sha256':a.context_sha256,
            'compiler_sha256':ctx['compiler_sha256'],'executor_sha256':a.executor_sha256,
            'command':command,'spec_sha256':sha(spec),'driver_sha256':sha(Path(__file__)),
            'source_first_main_PV_accepted':False,'optional_claims_accepted':False,
            'old_application_objects_imported':False,'original_outcome_unchanged':True,
            'posthoc_verification_only':True,'submitted_Python_executed':False}
    if run.returncode==0:
        expected=helpers+foundation+shards+['Psi2Certificate','D30EfficientAuditV2',
                  'D30SyntaxRegression','Psi2LogSource','Psi2Audit','D30OptionalAudit']
        receipts=[load(logs/(n+'.receipt.json'))for n in expected]
        need(all(r['returncode']==0 and r['object_sha256']for r in receipts),
             'missing accepted proof object')
        need('D30_ALL120_LEAVES_AND_ROOT_AUDIT_PASS'in(logs/'D30EfficientAuditV2.stdout').read_text(),
             'actual main source/120leaf gate absent')
        text=(logs/'D30OptionalAudit.stdout').read_text()
        need(text.count('D30_EXACT_SELECTED_ROOT ')==7 and
             'D30_ALL7_EXACT_SELECTED_ROOTS_STD3_PASS'in text,'selected roots incomplete')
        result.update(status='PASS_D30_COMPLETE_FRESH_SOURCE_GRAPH_ALL120_MAIN_AND_7_ROOTS_STD3',
            source_first_main_PV_accepted=True,optional_claims_accepted=True,
            modules=receipts,main_statement='101<=x<12001: |psi(x)-x|<=.8032351 sqrt(x)',
            separate_kernel_only_statement='17<=x<12001: |psi(x)-x|<=.80323487 sqrt(x)',
            distinction='The .80323487 refinement is not an output of the verified C program.')
    save(a.out/'RESULT.json',result)
    print(result['status'])
    need(run.returncode==0,'source-cold replay failed; logs preserved')

if __name__=='__main__':
    main()

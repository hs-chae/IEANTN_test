#!/usr/bin/env python3
"""Portable source-only D30 entrypoint; no application proof objects are shipped.

All source archive members are checked before staging. Full mode rebuilds every
application proof and independently regenerates the original proposed source and
numeric trace data inside the offline worker. Original primary results are fixed.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tarfile
import time

HERE=Path(__file__).resolve().parent
ARCHIVE_SHA='2d16dd012201a60b23bb52188508d1b3144863aeac6e24df8e2429f05a72b6a0'
INPUTS_SHA='d4cc53b7475602b645ca67ffc63bd4c49db73f588a2f3d9de6eeeac3c3ed0963'
COMPILER_SHA='e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550'

def need(ok,message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    def pairs(rows):
        out={}
        for key,value in rows:
            need(key not in out,'duplicate JSON key: '+key)
            out[key]=value
        return out
    def bad(value):
        raise ValueError('nonfinite JSON '+value)
    return json.loads(path.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--context-sha256')
    ap.add_argument('--executor',type=Path,default=HERE/'runtime/offline_executor.py')
    ap.add_argument('--executor-sha256',default='79c1428403befb974bf4daeada0c130addd60ff952cef4b62ca74ef18ae6d79d')
    ap.add_argument('--out',type=Path,required=True)
    modes=ap.add_mutually_exclusive_group()
    modes.add_argument('--preflight',action='store_true')
    modes.add_argument('--prepare',action='store_true')
    a=ap.parse_args()
    if a.context_sha256 is None:
        a.context_sha256=sha(a.context)
    need(not a.out.exists(),'fresh output required')
    need(sha(a.context)==a.context_sha256,'context changed')
    need(sha(a.executor)==a.executor_sha256,'offline executor changed')
    ctx=load(a.context);provenance=load(HERE/'PROVENANCE.json')
    need(ctx['compiler_sha256']==COMPILER_SHA and sha(Path(ctx['compiler']))==COMPILER_SHA,
         'different Lean compiler')
    need(ctx['generic_dependencies']==provenance['generic_dependencies'],
         'different generic dependency revisions')
    archive=HERE/'locked-inputs.tar.gz'
    need(sha(archive)==ARCHIVE_SHA==provenance['archive_sha256'],'source archive changed')
    a.out.mkdir(parents=True)
    inputs=a.out/'inputs';inputs.mkdir()
    expected={r['path']:r for r in provenance['archive_members']}
    need(len(expected)==33,'exact33 source archive members required')
    with tarfile.open(archive,'r:gz')as tar:
        members=tar.getmembers()
        need(len(members)==33 and {m.name for m in members}==set(expected),
             'archive member set differs')
        need(sum(m.size for m in members)<2**20,'unexpected source archive size')
        for member in members:
            rel=Path(member.name)
            need(member.isfile() and not rel.is_absolute() and '..'not in rel.parts,
                 'unsupported archive member')
            row=expected[member.name]
            need(member.size==row['bytes'],'archive member size changed')
            stream=tar.extractfile(member)
            need(stream is not None,'missing archive file data')
            data=stream.read()
            need(hashlib.sha256(data).hexdigest()==row['sha256'],'archive source changed')
            target=inputs/rel;target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(data)
    need(sha(inputs/'INPUTS.json')==INPUTS_SHA,'locked input manifest changed')
    command=[sys.executable,str(HERE/'reproduce_source_graph.py'),
        '--inputs',str(inputs),'--inputs-sha256',INPUTS_SHA,
        '--context',str(a.context),'--context-sha256',a.context_sha256,
        '--executor',str(a.executor),'--executor-sha256',a.executor_sha256,
        '--out',str(a.out/'proof')]
    if a.preflight:command.append('--preflight')
    if a.prepare:command.append('--prepare-only')
    started=time.monotonic()
    run=subprocess.run(command)
    need(run.returncode==0,'source-graph stage failed; preserved output')
    staged=[]
    for row in provenance['accepted_source_graph']:
        source=a.out/'proof/source'/row['generated_source_relative']
        need(sha(source)==row['sha256'],'prepared proof source differs from accepted cold replay')
        staged.append({'module':row['module'],'source':str(source),
                       'source_sha256':row['sha256']})
    receipt={'status':'PASS_PORTABLE_SOURCE_STAGING_ONLY_NO_PROOF_ACCEPTANCE',
        'source_staging_matches_accepted28_module_cold_replay':True,
        'staged_modules':staged,'source_archive_sha256':ARCHIVE_SHA,
        'inputs_sha256':INPUTS_SHA,'context_sha256':a.context_sha256,
        'driver_sha256':sha(Path(__file__)),'source_graph_command':command,
        'original_exposure_outcome_unchanged':True,'old_application_objects_imported':False}
    if a.prepare:
        spec=load(a.out/'proof/EXECUTOR_SPEC.json')
        need('/source_pv'not in spec['env']['LEAN_PATH'],'application object fallback')
        need(not any(x['path']in ['/source_pv','/representation','/task',
             '/usr/lib/python3/dist-packages/mpmath','/usr/lib/python3/dist-packages/sympy']
             for x in spec['entries']),'unnecessary predecessor mount retained')
        receipt['status']='PREPARED_PORTABLE_SOURCE_AND_OFFLINE_RUNTIME_NO_PROOF_ACCEPTANCE'
    if not a.preflight and not a.prepare:
        main_receipt=load(a.out/'proof/RESULT.json')
        need(main_receipt['status']==
             'PASS_D30_COMPLETE_FRESH_SOURCE_GRAPH_ALL120_MAIN_AND_7_ROOTS_STD3',
             'complete source proof not accepted')
        regen=[sys.executable,str(HERE/'regenerate_inputs.py'),
             '--inputs',str(inputs),'--inputs-sha256',INPUTS_SHA,
             '--cold-spec',str(a.out/'proof/EXECUTOR_SPEC.json'),
             '--executor',str(a.executor),'--out',str(a.out/'regeneration')]
        done=subprocess.run(regen)
        need(done.returncode==0,'proposal regeneration failed')
        regeneration=load(a.out/'regeneration/RESULT.json')
        need(regeneration['status']=='PASS_ALL9_EXACT_D30_PROPOSAL_REGENERATIONS_NORMAL_O_OO',
             'exact regeneration incomplete')
        receipt.update(status='PASS_PORTABLE_D30_FULL_SOURCE_PROOFS_AND_EXACT_DATA_REGENERATION',
            main_receipt_sha256=sha(a.out/'proof/RESULT.json'),
            regeneration_receipt_sha256=sha(a.out/'regeneration/RESULT.json'))
    receipt['seconds']=time.monotonic()-started
    temp=a.out/'RESULT.json.tmp';temp.write_text(json.dumps(receipt,indent=2)+'\n')
    os.replace(temp,a.out/'RESULT.json')
    print(receipt['status'])

if __name__=='__main__':
    main()

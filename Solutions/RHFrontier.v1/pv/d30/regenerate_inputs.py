#!/usr/bin/env python3
"""Regenerate original D30 proposals inside the offline worker, never on host.

Original proposal scripts are not acceptance validators. Their outputs must equal
the locked, independently kernel-checked source in every Python optimization mode.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import time

def need(ok,message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--inputs',type=Path,required=True)
    ap.add_argument('--inputs-sha256',required=True)
    ap.add_argument('--cold-spec',type=Path,required=True)
    ap.add_argument('--executor',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args();need(not a.out.exists(),'fresh output required')
    need(sha(a.inputs/'INPUTS.json')==a.inputs_sha256,'input manifest changed')
    manifest=json.loads((a.inputs/'INPUTS.json').read_text())
    for row in manifest['files']:
        need(sha(a.inputs/row['path'])==row['sha256'],'source input changed')
    a.out.mkdir(parents=True);coordinator=a.out/'coordinator';coordinator.mkdir()
    output=a.out/'output';output.mkdir()
    expected={name:sha(a.inputs/'selected'/name)for name in
              ['Psi2Certificate.lean','Psi2LogSource.lean','Psi2Syntax.lean']}
    worker='EXPECTED='+repr(expected)+'\n'+'''import hashlib,json,pathlib,shutil,subprocess
OUT=pathlib.Path('/regenerated');LOCKED=pathlib.Path('/locked-inputs/selected')
def need(x,m):
 if not x:raise RuntimeError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
rows=[]
for tag,mode in [('normal',[]),('O',['-O']),('OO',['-OO'])]:
 target=OUT/tag;target.mkdir()
 for name in ['finite_psi2.c','make_cert.py','make_syntax.py']:
  shutil.copyfile(LOCKED/name,target/name)
 for script,args,generated in [('make_cert.py',[],'Psi2Certificate.lean'),('make_cert.py',['--log'],'Psi2LogSource.lean'),('make_syntax.py',[],'Psi2Syntax.lean')]:
  command=['/usr/bin/python3.10',*mode,'-I','-B',str(target/script),*args]
  run=subprocess.run(command,cwd=target,capture_output=True,text=True)
  need(run.returncode==0,'proposal generator failed '+script+' '+tag)
  actual=sha(target/generated)
  need(actual==EXPECTED[generated],'untrusted proposal changed source bytes '+generated+' '+tag)
  rows.append({'python_optimization':tag,'command':command,'generated':generated,'sha256':actual,'stdout':run.stdout,'stderr':run.stderr,'returncode':run.returncode})
receipt={'status':'PASS_ALL9_EXACT_D30_PROPOSAL_REGENERATIONS_NORMAL_O_OO','rows':rows,'original_asserts_not_trusted_for_acceptance':True,'all_acceptance_checks_use_explicit_errors':True,'submitted_proposal_Python_executed_only_inside_offline_sandbox':True,'proposal_generation_not_source_PV_by_itself':True,'kernel_proof_acceptance_required_separately':True}
(OUT/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\\n')
print(receipt['status'])
'''
    (coordinator/'worker.py').write_text(worker)
    spec=json.loads(a.cold_spec.read_text());(a.out/'executor-root').mkdir()
    spec['root']=str(a.out/'executor-root');spec['cwd']='/regenerated'
    spec['command']=['/usr/bin/python3.10','-I','-B','/regen-coordinator/worker.py']
    spec['entries']=[r for r in spec['entries']if r['path']not in
        ['/work/submission','/work/objects','/coordinator','/review-logs','/review-bin/time']]
    spec['entries'] += [{'kind':'ro','path':'/locked-inputs','source':str(a.inputs.resolve())},
        {'kind':'ro','path':'/regen-coordinator','source':str(coordinator.resolve())},
        {'kind':'rw','path':'/regenerated','source':str(output.resolve())}]
    need(spec['network']=='offline','offline execution required')
    target=a.out/'EXECUTOR_SPEC.json';target.write_text(json.dumps(spec,indent=2)+'\n')
    command=['unshare','--user','--map-root-user','--mount','--propagation','private','--',
             '/usr/bin/python3.10','-I','-B',str(a.executor),str(target)]
    t=time.monotonic()
    with(a.out/'executor.stdout').open('wb')as out,(a.out/'executor.stderr').open('wb')as err:
        run=subprocess.run(command,stdout=out,stderr=err)
    need(run.returncode==0,'sandboxed regeneration failed; preserved output')
    result=json.loads((output/'RESULT.json').read_text())
    need(len(result['rows'])==9,'incomplete generator coverage')
    result.update(seconds=time.monotonic()-t,inputs_sha256=a.inputs_sha256,
                  executor_spec_sha256=sha(target),driver_sha256=sha(Path(__file__)))
    (a.out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])

if __name__=='__main__':
    main()

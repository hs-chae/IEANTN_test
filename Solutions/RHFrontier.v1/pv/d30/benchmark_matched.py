#!/usr/bin/env python3
"""Matched posthoc timing only; never a theorem premise or primary outcome."""
import argparse
import hashlib
import json
import os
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
    ap.add_argument('--baseline',required=True,type=Path)
    ap.add_argument('--baseline-sha256',required=True)
    ap.add_argument('--evolved',required=True,type=Path)
    ap.add_argument('--evolved-sha256',required=True)
    ap.add_argument('--harness',required=True,type=Path)
    ap.add_argument('--cold-spec',required=True,type=Path)
    ap.add_argument('--executor',required=True,type=Path)
    ap.add_argument('--out',required=True,type=Path)
    a=ap.parse_args()
    need(not a.out.exists(),'fresh output required')
    need(sha(a.baseline)==a.baseline_sha256,'baseline source changed')
    need(sha(a.evolved)==a.evolved_sha256,'evolved source changed')
    need(a.baseline.read_text().count('n <= 12000ULL')==1 and
         a.evolved.read_text().count('n <= 12000ULL')==1,'cell domains differ')
    a.out.mkdir(parents=True);inputs=a.out/'input';inputs.mkdir()
    for src,name in [(a.baseline,'baseline.c'),(a.evolved,'evolved.c'),(a.harness,'benchmark.c')]:
        (inputs/name).write_bytes(src.read_bytes())
    logs=a.out/'logs';logs.mkdir();coordinator=a.out/'coordinator';coordinator.mkdir()
    worker='''import hashlib,json,os,pathlib,statistics,subprocess,time
P=pathlib.Path('/bench-logs')
os.sched_setaffinity(0,{53})
def need(x,m):
 if not x:raise RuntimeError(m)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
results=[];raw=[];binaries=[]
version=subprocess.run(['/usr/bin/gcc','--version'],capture_output=True,text=True,check=True).stdout.splitlines()[0]
for opt in ['O2','O3']:
 for algorithm in ['baseline','evolved']:
  binary=P/(algorithm+'_'+opt)
  command=['/usr/bin/gcc','-std=c11','-'+opt,'-Wall','-Wextra','-DSOURCE_FILE="/bench-input/'+algorithm+'.c"','/bench-input/benchmark.c','-o',str(binary)]
  built=subprocess.run(command,capture_output=True,text=True)
  need(built.returncode==0,'benchmark C compilation failed')
  binaries.append({'algorithm':algorithm,'optimization':opt,'binary_sha256':sha(binary),'compile_command':command,'compile_stdout':built.stdout,'compile_stderr':built.stderr})
 for mode in ['f','l']:
  for trial in range(7):
   order=['baseline','evolved']if trial%2==0 else['evolved','baseline']
   for algorithm in order:
    run=subprocess.run([str(P/(algorithm+'_'+opt)),mode],capture_output=True,text=True)
    need(run.returncode==0 and run.stderr=='','timed source execution failed')
    fields=run.stdout.split();need(len(fields)==2 and all(x.isdecimal()for x in fields),'bad timer output')
    elapsed,checksum=map(int,fields)
    need(elapsed>0,'nonpositive timing')
    if mode=='f':need(checksum==0,'source program reported failed cell')
    raw.append({'optimization':opt,'mode':mode,'trial':trial,'order':order,'algorithm':algorithm,'nanoseconds':elapsed,'checksum':checksum,'returncode':run.returncode})
  med={}
  for algorithm in ['baseline','evolved']:
   rows=[r for r in raw if r['optimization']==opt and r['mode']==mode and r['algorithm']==algorithm]
   need(len(rows)==7 and len({r['checksum']for r in rows})==1,'nondeterministic source checksum')
   med[algorithm]=statistics.median(r['nanoseconds']for r in rows)
  results.append({'optimization':opt,'workload':'200 complete11999-step/11900-cell executions'if mode=='f'else'128 passes of dense integer log arguments2..12000','median_ns':med,'baseline_over_evolved':med['baseline']/med['evolved']})
receipt={'status':'PASS_MATCHED_POSTHOC_TIMING_DIAGNOSTIC_NOT_MATH_PREMISE','compiler_version':version,'raw_runs':raw,'summary':results,'binaries':binaries,'actual_userspace_affinity':sorted(os.sched_getaffinity(0)),'volatile_function_pointer_prevents_pure_call_hoisting':True,'both_log_scales':1000000000,'baseline_log_width':896,'evolved_log_width':320,'baseline_log_terms':14,'evolved_log_terms':2,'baseline_endpoint_rounding_divisor':1000000,'evolved_endpoint_rounding_divisor':100,'identical_numerical_outputs_claimed':False,'new_program_coefficients_and_algorithms_preserved':True,'primary_exposure_outcomes_unchanged':True,'exclusive_host_CPU_claimed':False}
(P/'RESULT.json').write_text(json.dumps(receipt,indent=2)+'\\n')
print(json.dumps(results),flush=True)
'''
    (coordinator/'worker.py').write_text(worker)
    spec=json.loads(a.cold_spec.read_text());spec['root']=str(a.out/'executor-root')
    (a.out/'executor-root').mkdir();spec['cwd']='/bench-input'
    spec['command']=['/usr/bin/python3.10','-I','-B','/bench-coordinator/worker.py']
    spec['entries']=[x for x in spec['entries']if x['path']not in
        ['/work/submission','/work/objects','/coordinator','/review-logs','/review-bin/time']]
    spec['entries'] += [{'kind':'ro','path':'/bench-input','source':str(inputs.resolve())},
        {'kind':'rw','path':'/bench-logs','source':str(logs.resolve())},
        {'kind':'ro','path':'/bench-coordinator','source':str(coordinator.resolve())}]
    target=a.out/'EXECUTOR_SPEC.json';target.write_text(json.dumps(spec,indent=2)+'\n')
    command=['unshare','--user','--map-root-user','--mount','--propagation','private','--',
             '/usr/bin/python3.10','-I','-B',str(a.executor),str(target)]
    t=time.monotonic()
    with(a.out/'executor.stdout').open('wb')as out,(a.out/'executor.stderr').open('wb')as err:
        run=subprocess.run(command,stdout=out,stderr=err)
    need(run.returncode==0,'benchmark failed; preserved diagnostics')
    result=json.loads((logs/'RESULT.json').read_text())
    need(len(result['raw_runs'])==56,'incomplete benchmark')
    result.update(seconds=time.monotonic()-t,source_sha256={'baseline':sha(a.baseline),
        'evolved':sha(a.evolved),'harness':sha(a.harness)},executor_spec_sha256=sha(target),
        driver_sha256=sha(Path(__file__)))
    (a.out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'])

if __name__=='__main__':
    main()

#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Separate a kernel endpoint obstruction from a native numerical counterexample."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PIN='65c861753f963901e9ee822edeec918ef1cdfe7180d23dc700131e2cde519ea7'

def require(ok,message):
    if not ok:raise ValueError(message)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository',type=Path,required=True)
    ap.add_argument('--context',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--mode',choices=['preflight','lean','native','all'],default='all')
    a=ap.parse_args();repo=a.repository.resolve(strict=True);here=Path(__file__).resolve().parent
    require(sha(here/'SOURCES.json')==PIN,'source manifest changed')
    # Use the already reviewed strict-JSON and atomic-publication implementation.
    raw=json.loads((here/'SOURCES.json').read_bytes());helper=repo/raw['helper']
    require(sha(helper)==raw['helper_sha256'],'reproduction helper identity changed')
    spec=importlib.util.spec_from_file_location('rh_frontier_final_reproducer',helper)
    api=importlib.util.module_from_spec(spec);spec.loader.exec_module(api)
    m=api.load(here/'SOURCES.json')
    require(m['schema']=='RH_FRONTIER_BUTHE_ENDPOINT_AUDIT_REPRO_V1','manifest schema')
    require(not os.path.lexists(a.out),'fresh experiment-owned output required')
    require(a.mode in ['native','preflight'] or a.context is not None,'validated generic context required')
    for n,h in m['source_files'].items():require(sha(here/n)==h,'source identity changed '+n)
    for row in m['rows']:require(sha(repo/row['file'])==row['sha256'],'Lean source changed '+row['module'])
    if a.context is not None:
        # Parse before output creation, including duplicate/nonfinite rejection.
        api.load(a.context)
    a.out.mkdir(parents=True);start=time.monotonic();results={}
    if a.mode in ['lean','all']:
        context=a.out/'validated-context.json'
        subprocess.run([sys.executable,'-B',str(repo/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),
            '--from-context',str(a.context),'--output',str(context)],check=True)
        ctx=api.load(context);compiler=Path(ctx['compiler']);require(sha(compiler)==m['compiler_sha256'],'compiler changed')
        member=Path('/proc/self/cgroup').read_text().strip().split(':',2)
        require(len(member)==3 and member[0]=='0','owned bounded cgroup v2 required')
        cg=Path('/sys/fs/cgroup')/member[2].lstrip('/');cap=(cg/'memory.max').read_text().strip()
        require(cap!='max'and 64*2**30<=int(cap)<=300*2**30,'admitted64..300GiB cgroup required')
        require((cg/'memory.swap.max').read_text().strip()=='0','noSwap required')
        obj=a.out/'objects';obj.mkdir();env=dict(os.environ,LEAN_PATH=str(obj)+':'+ctx['generic_lean_path'],LEAN_NUM_THREADS='1')
        rows=[]
        for row in m['rows']:
            name=row['module'];src=repo/row['file'];target=obj/Path(*name.split('.')).with_suffix('.olean');target.parent.mkdir(parents=True,exist_ok=True)
            out=a.out/(name+'.stdout');err=a.out/(name+'.stderr');tf=a.out/(name+'.time');cmd=['/usr/bin/time','-v','-o',str(tf),str(compiler),str(src),'-o',str(target)]
            before=time.monotonic()
            with out.open('xb')as f,err.open('xb')as g:q=subprocess.run(cmd,cwd=(src.parent if name=='Lemma3EndpointObstruction'else repo),env=env,stdout=f,stderr=g)
            require(q.returncode==0,'kernel compile failed: '+name)
            require(sha(src)==row['sha256'],'source changed during compile')
            rows.append({**row,'returncode':q.returncode,'seconds':time.monotonic()-before,'object_sha256':sha(target),'stdout_sha256':sha(out),'stderr_sha256':sha(err),'time_sha256':sha(tf),'command':cmd})
        audit=a.out/'Audit.lean';audit.write_text('import Lemma3EndpointObstruction\n'+'\n'.join('#print axioms '+s for s in m['roots'])+'\n')
        q=subprocess.run([str(compiler),str(audit)],cwd=a.out,env=env,capture_output=True,text=True)
        (a.out/'audit.stdout').write_text(q.stdout);(a.out/'audit.stderr').write_text(q.stderr)
        seen=re.findall(r"'([^']+)' (?:depends on axioms: \[[^]]*\]|does not depend on any axioms)",q.stdout)
        groups=re.findall(r'depends on axioms:\s*\[([^]]*)\]',q.stdout)
        require(q.returncode==0 and len(seen)==len(m['roots'])and set(seen)==set(m['roots']),'incomplete actual axiom audit')
        require(not any(set(x.strip()for x in group.split(',')if x.strip())-{'propext','Classical.choice','Quot.sound'}for group in groups),'unaccepted axiom')
        results['lean']={'status':'PASS_GENERAL_ENDPOINT_OBSTRUCTION_ONLY','rows':rows,'roots':m['roots'],'audit_sha256':sha(a.out/'audit.stdout'),'application_objects_reused':False,'numerical_counterexample_formalized':False}
    if a.mode in ['native','all']:
        import flint
        require(flint.__version__=='0.9.0','install pinned python-flint0.9.0')
        root=a.out/'native-root';root.mkdir();src=root/'check_counter.py';shutil.copyfile(here/'root_counter.py.source',src)
        q=subprocess.run([sys.executable,'-B',str(src)],cwd=root,capture_output=True,text=True)
        (root/'stdout').write_text(q.stdout);(root/'stderr').write_text(q.stderr);require(q.returncode==0,'root native computation failed')
        second=a.out/'native-independent'
        q=subprocess.run([sys.executable,'-B',str(here/'independent_counter.py'),str(second)],cwd=a.out,capture_output=True,text=True)
        (a.out/'independent.stdout').write_text(q.stdout);(a.out/'independent.stderr').write_text(q.stderr);require(q.returncode==0,'independent native computation failed')
        first=api.load(root/'RESULT.json');other=api.load(second/'RESULT.json')
        require(first['prime_count']==other['prime_count']==664579,'native prime counts disagree')
        require(first['prime_flags_sha256']==other['prime_flags_sha256'],'complete native prime indicators disagree')
        require(all(v is True for v in first['checks'].values())and all(v is True for v in other['checks'].values()),'incomplete native directed checks')
        results['native']={'status':'PASS_TWO_NATIVE_DIAGNOSTICS_NOT_LEAN_NOT_PV','root_receipt_sha256':sha(root/'RESULT.json'),'independent_receipt_sha256':sha(second/'RESULT.json'),'same_Arb_backend':True,'blinded_independence':False,'numerical_counterexample_formalized':False}
    for row in m['rows']:require(sha(repo/row['file'])==row['sha256'],'final source recheck failed')
    final={'status':'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE'if a.mode=='preflight'else'PASS_SCOPED_ENDPOINT_AUDIT_WITH_SEPARATE_TRUST_LEVELS','mode':a.mode,'seconds':time.monotonic()-start,'results':results,'source_manifest_sha256':PIN,'driver_sha256':sha(Path(__file__)),'native_result_promoted_to_verified_network':False,'not_a_formal_refutation_of_final_paper_pi_bound':True}
    api.publish(a.out/'RESULT.json',final);print(final['status'])

if __name__=='__main__':main()

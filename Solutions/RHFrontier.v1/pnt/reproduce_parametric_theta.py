#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Replay one generic finite-band theta module after the accepted base pipeline."""
from pathlib import Path
import argparse
import os
import re
import subprocess
import sys
import time
from reproduce_finite_psi_theta import HERE, ROOT, need, sha, load, publish, accepted_prefix

MANIFEST_SHA = '50eb2a843fea8df9bf0467fd293c92da6badfc37c3f7a1388b8cae7f169d5ef8'

def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--base',type=Path,required=True)
    ap.add_argument('--psi-prefix',type=Path)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--preflight-only',action='store_true')
    a = ap.parse_args()
    need(not os.path.lexists(a.out),'Fresh output required')
    manifest_path = HERE/'FINITE_PSI_THETA_PARAMETRIC.json'
    need(sha(manifest_path)==MANIFEST_SHA,'Parametric source manifest changed')
    m = load(manifest_path)
    need(sha(HERE/'reproduce_finite_psi_theta.py')==m['frozen_base_driver_sha256'],
         'Base verification helper changed')
    base_manifest_path = HERE/m['frozen_base_manifest']
    need(sha(base_manifest_path)==m['frozen_base_manifest_sha256'],'Frozen base source manifest changed')
    base_manifest = load(base_manifest_path)
    source = ROOT/m['source']
    need(sha(source)==m['source_sha256'],'Parametric mathematical source changed')
    base = load(a.base/'RESULT.json')
    need(base['status']=='PASS_COMPLETE_SOURCE_FIRST_PSI_TO_FIRST_BLOCK_THETA_31_STD3_ROOTS'
         and base['combined_modules']==38 and base['new_roots']==31,
         'Accepted complete base source/math pipeline required')
    need(len(base['rows'])==10,'Missing base extension module')
    for actual,expected in zip(base['rows'],base_manifest['modules']):
        need(actual['module']==expected['module'] and actual['returncode']==0
             and actual['source_sha256']==expected['sha256'],'Wrong base source association')
        need(sha(ROOT/expected['source'])==expected['sha256'],'Current frozen base source changed')
        obj = a.base/'objects'/Path(*expected['module'].split('.')).with_suffix('.olean')
        need(sha(obj)==actual['object_sha256'],'Base object association mismatch')
    need(len(m['roots'])==10 and len(set(m['roots']))==10,'Exact ten parametric roots required')
    a.out.mkdir(parents=True)
    context_path = a.out/'validated-context.json'
    subprocess.run([sys.executable,str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),
        '--from-context',str(a.context),'--output',str(context_path)],check=True)
    context = load(context_path)
    need(base['compiler_sha256']==context['compiler_sha256'],'Base compiler changed')
    prefix_path = ROOT/base_manifest['psi_prefix_manifest']
    need(sha(prefix_path)==base_manifest['psi_prefix_manifest_sha256'],'Original psi manifest changed')
    prefix = load(prefix_path)
    prefix['manifest_sha256'] = sha(prefix_path)
    csource = ROOT/prefix['C_source']
    need(sha(csource)==prefix['C_source_sha256'],'Actual numerical C source changed')
    for r in prefix['modules']:
        need(sha(ROOT/r['source'])==r['sha256'],'Psi source changed')
    psi_dir = a.psi_prefix or Path(base['accepted_prefix']['receipt']).parent
    association = accepted_prefix(psi_dir,prefix,context['compiler_sha256'])
    if a.preflight_only:
        publish(a.out/'RESULT.json',dict(status='PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE',
            roots=10,manifest_sha256=MANIFEST_SHA,accepted_prefix=association))
        return
    objects = a.out/'objects'
    objects.mkdir()
    snapshot = a.out/'FinitePsiThetaParametric.lean'
    snapshot.write_bytes(source.read_bytes())
    target = objects/'FinitePsiThetaParametric.olean'
    env = dict(os.environ,LEAN_PATH=':'.join([str(objects.resolve()),str((a.base/'objects').resolve()),
        str((psi_dir/'objects').resolve()),context['generic_lean_path']]))
    command = [context['compiler'],'-j1','--root='+str(a.out.resolve()),'-o',str(target.resolve()),str(snapshot.resolve())]
    start = time.monotonic()
    with (a.out/'stdout.log').open('xb') as stdout,(a.out/'stderr.log').open('xb') as stderr:
        run = subprocess.run(['/usr/bin/time','-v','-o',str(a.out/'compile.time'),*command],
            cwd=a.out,env=env,stdout=stdout,stderr=stderr)
    text = (a.out/'stdout.log').read_text()+'\n'+(a.out/'stderr.log').read_text()
    need(run.returncode==0 and target.is_file(),'Parametric Lean compile failed')
    need(not re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text,re.I),'Compiler failure diagnostic')
    roots = {name:sorted(x.strip() for x in value.split(',') if x.strip())
        for name,value in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)}
    for name in m['roots']:
        need(name in roots and set(roots[name])<={'propext','Classical.choice','Quot.sound'},
             'Missing parametric theorem or nonstandard axiom: '+name)
    need('THETA_PARAMETRIC_AUDIT_PASS roots=10 edges=4' in text,'Missing actual-input proof audit')
    need(sha(csource)==prefix['C_source_sha256'],'C source changed during verification')
    need(sha(source)==m['source_sha256'] and sha(manifest_path)==MANIFEST_SHA,
         'Source changed during verification')
    rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',(a.out/'compile.time').read_text())
    publish(a.out/'RESULT.json',dict(status='PASS_PARAMETRIC_THETA_TEN_STD3_ROOTS_ACTUAL_CURRENT_SOURCE_INSTANTIATION',
        source_sha256=m['source_sha256'],object_sha256=sha(target),roots=roots,
        command=command,seconds=time.monotonic()-start,
        peak_individual_compiler_RSS_KiB=int(rss[1])if rss else None,
        final_artifact_disk_bytes=sum(p.stat().st_size for p in a.out.rglob('*')if p.is_file()),
        compiler_sha256=context['compiler_sha256'],manifest_sha256=MANIFEST_SHA,
        base_receipt_sha256=sha(a.base/'RESULT.json'),accepted_prefix=association,
        source_associated_replay_not_a_fresh_39_module_run=True,
        unverified_candidate_coefficient_asserted=False,driver_sha256=sha(Path(__file__)),
        stdout_sha256=sha(a.out/'stdout.log'),stderr_sha256=sha(a.out/'stderr.log')))
    print('PASS_PARAMETRIC_THETA_TEN_STD3_ROOTS_ACTUAL_CURRENT_SOURCE_INSTANTIATION')

if __name__=='__main__':
    main()

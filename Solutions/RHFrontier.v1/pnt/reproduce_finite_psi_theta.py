#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Replay the actual C finite-psi provider and its complete theta consumers.

Default: fresh28-module source-first prefix, then six canonical and four math
modules. --accepted-psi explicitly reuses an exact accepted source-cold prefix;
that development/reconciliation mode is never called a fresh38-module run.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MANIFEST_SHA = '715a3bd2cb9798ea15dc9f32aa335842576a06c061db4df85ccd4a44a1969b80'

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    need(path.is_file() and not path.is_symlink(), 'Missing or aliased file: '+str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    def pairs(items):
        value = {}
        for key, item in items:
            need(key not in value, 'Duplicate JSON key: '+key)
            value[key] = item
        return value
    def bad(value):
        raise ValueError('Nonfinite JSON: '+value)
    return json.loads(path.read_bytes(), object_pairs_hook=pairs, parse_constant=bad)

def publish(path, value):
    need(not path.exists(), 'Fresh acceptance receipt required')
    temp = path.with_name('.'+path.name+'.pending')
    temp.write_text(json.dumps(value, indent=2, allow_nan=False)+'\n')
    os.link(temp, path)
    temp.unlink()

def accepted_prefix(directory, prefix, compiler_sha):
    result = load(directory/'RESULT.json')
    need(result['status']=='PASS_COMPLETE_28MODULE_SOURCE_COLD_PSI_08033_AND_MATCHED_KERNEL_CONTROL',
         'Complete accepted source-first prefix required')
    need(result['application_objects_reused'] is False and result['modules']==28,
         'The accepted prefix must itself be source-cold')
    need(result['compiler_sha256']==compiler_sha, 'Prefix compiler mismatch')
    need(result['manifest_sha256']==prefix['manifest_sha256'], 'Prefix manifest mismatch')
    need(result['C_source_sha256']==prefix['C_source_sha256'], 'C source mismatch')
    rows = result['rows']
    need(len(rows)==28 and [r['module'] for r in rows]==prefix['module_order'],
         'Exact complete prefix row order required')
    for actual, expected in zip(rows, prefix['modules']):
        need(actual['returncode']==0 and actual['source_sha256']==expected['sha256'],
             'Unaccepted or different source module: '+expected['module'])
        path = directory/'objects'/Path(*expected['module'].split('.')).with_suffix('.olean')
        need(sha(path)==actual['object_sha256'], 'Object association mismatch: '+expected['module'])
    audit = directory/'28-FinitePsiTrustAudit.stdout'
    need('PSI_TRUST_AUDIT_PASS roots=9 edges=7' in audit.read_text(), 'Missing complete prefix trust audit')
    physical = load(directory/'physical/RESULT.json')
    need(physical['status']=='ACTUAL_C_FOUR_BUILDS_PASS_NOT_A_LEAN_PROOF'
         and physical['source_sha256']==prefix['C_source_sha256']
         and physical['expected_stdout']=='0\n' and len(physical['rows'])==4,
         'Four source-associated physical executions required')
    return {'receipt':str(directory/'RESULT.json'), 'receipt_sha256':sha(directory/'RESULT.json'),
            'physical_sha256':sha(directory/'physical/RESULT.json'), 'objects':str(directory/'objects')}

def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--accepted-psi', type=Path)
    ap.add_argument('--preflight-only', action='store_true')
    a = ap.parse_args()
    need(not os.path.lexists(a.out), 'Fresh output directory required')
    manifest_path = HERE/'FINITE_PSI_THETA_SOURCES.json'
    need(sha(manifest_path)==MANIFEST_SHA, 'Theta source manifest changed')
    manifest = load(manifest_path)
    prefix_path = ROOT/manifest['psi_prefix_manifest']
    need(sha(prefix_path)==manifest['psi_prefix_manifest_sha256'], 'Psi source manifest changed')
    prefix = load(prefix_path)
    prefix['manifest_sha256'] = sha(prefix_path)
    need(len(manifest['modules'])==10 and sum(len(r['roots']) for r in manifest['modules'])==31,
         'Exact ten-module/31-root extension required')
    all_modules = prefix['modules']+manifest['modules']
    need(len(all_modules)==38 and len({r['module'] for r in all_modules})==38,
         'Duplicate or missing source module in combined cone')
    for row in all_modules:
        source = ROOT/row['source']
        need(source.resolve().is_relative_to(ROOT) and sha(source)==row['sha256'],
             'Source changed: '+row['module'])
    need(sha(ROOT/prefix['C_source'])==prefix['C_source_sha256'], 'Actual C source changed')
    a.out.mkdir(parents=True)
    context_path = a.out/'validated-context.json'
    subprocess.run([sys.executable, str(ROOT/'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'),
        '--from-context',str(a.context),'--output',str(context_path)],check=True)
    context = load(context_path)
    association = None
    if a.accepted_psi:
        association = accepted_prefix(a.accepted_psi, prefix, context['compiler_sha256'])
    if a.preflight_only:
        publish(a.out/'RESULT.json',dict(status='PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE',
            modules=38,new_roots=31,accepted_prefix=association,manifest_sha256=MANIFEST_SHA))
        return
    start = time.monotonic()
    if a.accepted_psi is None:
        prefix_out = a.out/'psi-source-cold'
        subprocess.run([sys.executable, str(HERE.parent/'pv/reproduce_psi.py'),
            '--context',str(context_path),'--out',str(prefix_out)],check=True)
        association = accepted_prefix(prefix_out,prefix,context['compiler_sha256'])
    else:
        prefix_out = a.accepted_psi
    objects = a.out/'objects'
    source = a.out/'source'
    objects.mkdir()
    source.mkdir()
    env = dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+str((prefix_out/'objects').resolve())+':'+context['generic_lean_path'])
    receipts = []
    for i,row in enumerate(manifest['modules'],1):
        original = ROOT/row['source']
        snapshot = source/Path(*row['module'].split('.')).with_suffix('.lean')
        snapshot.parent.mkdir(parents=True,exist_ok=True)
        snapshot.write_bytes(original.read_bytes())
        target = objects/Path(*row['module'].split('.')).with_suffix('.olean')
        target.parent.mkdir(parents=True,exist_ok=True)
        stem = f'{i:02}-'+row['module'].replace('.','_')
        command = [context['compiler'],'-j1','--root='+str(source.resolve()),'-o',str(target.resolve()),str(snapshot.resolve())]
        t = time.monotonic()
        with (a.out/(stem+'.stdout')).open('xb') as out, (a.out/(stem+'.stderr')).open('xb') as err:
            run = subprocess.run(['/usr/bin/time','-v','-o',str(a.out/(stem+'.time')),*command],
                cwd=source,env=env,stdout=out,stderr=err)
        text = (a.out/(stem+'.stdout')).read_text()+'\n'+(a.out/(stem+'.stderr')).read_text()
        need(run.returncode==0 and target.is_file(), 'Compiler failed: '+row['module'])
        need(not re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text,re.I), 'Compiler diagnostic failure')
        records = {name:sorted(x.strip() for x in values.split(',') if x.strip())
            for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)}
        for root in row['roots']:
            need(root in records and set(records[root])<={'propext','Classical.choice','Quot.sound'},
                 'Missing root or nonstandard axiom: '+root)
        if row['module']=='FinitePsiThetaSourceConsumer':
            need('THETA_SOURCE_CONSUMER_AUDIT_PASS roots=8 edges=5' in text,'Missing actual source-consumer edges')
        if row['module']=='FinitePsiThetaFirstBlock':
            need('THETA_COMPLETE_AUDIT_PASS roots=9 edges=4' in text,'Missing complete first-block audit')
        need(sha(original)==row['sha256'], 'Source mutated during compilation')
        rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',(a.out/(stem+'.time')).read_text())
        receipt = dict(module=row['module'],source_sha256=row['sha256'],object_sha256=sha(target),
            returncode=run.returncode,seconds=time.monotonic()-t,command=command,
            peak_RSS_KiB=int(rss[1]) if rss else None,roots={k:records[k] for k in row['roots']},
            stdout_sha256=sha(a.out/(stem+'.stdout')),stderr_sha256=sha(a.out/(stem+'.stderr')))
        publish(a.out/(stem+'.COMPILED.json'),receipt)
        receipts.append(receipt)
        print('THETA_KERNEL_RC0 '+row['module'],flush=True)
    need(sha(manifest_path)==MANIFEST_SHA, 'Source manifest changed during replay')
    publish(a.out/'RESULT.json',dict(
        status='PASS_COMPLETE_SOURCE_FIRST_PSI_TO_FIRST_BLOCK_THETA_31_STD3_ROOTS',
        combined_modules=38,fresh_extension_modules=10,new_roots=31,
        full_38_module_source_cold_this_invocation=a.accepted_psi is None,
        explicitly_reused_accepted_campaign_prefix=a.accepted_psi is not None,
        accepted_prefix=association,seconds=time.monotonic()-start,
        max_individual_compiler_RSS_KiB=max(r['peak_RSS_KiB'] or 0 for r in receipts),
        compiler_sha256=context['compiler_sha256'],manifest_sha256=MANIFEST_SHA,
        driver_sha256=sha(Path(__file__)),rows=receipts,
        final_artifact_disk_bytes=sum(p.stat().st_size for p in a.out.rglob('*') if p.is_file()),
        assumptions_unchanged=True,all_real_domain=[10000000000,1728000000000],
        exact_pointwise_gain='(67/10000)*x^(1/6)',no_global_optimality_claim=True))

if __name__=='__main__':
    main()

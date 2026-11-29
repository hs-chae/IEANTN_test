#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Fresh kernel-only replay of the locked B29 numerical source and final facade."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
MANIFEST_SHA='78f9838e8d49b86a589427d0960948c5be1b46065d2000f86fffb0fa994c23bd'

def need(condition,message):
    if not condition:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def pairs(items):
    result={}
    for key,value in items:
        need(key not in result,'Duplicate JSON key: '+key)
        result[key]=value
    return result

def load(path):
    return json.loads(path.read_text(),object_pairs_hook=pairs,
        parse_constant=lambda value:(_ for _ in ()).throw(ValueError('Nonfinite JSON: '+value)))

def publish(path,value):
    temp=path.with_suffix('.tmp')
    with temp.open('x') as stream:
        json.dump(value,stream,ensure_ascii=False,indent=2)
        stream.write('\n')
    os.link(temp,path)
    temp.unlink()

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--preflight-only',action='store_true')
    a=ap.parse_args()
    need(not os.path.lexists(a.out),'Fresh experiment-owned output required')
    original_context=load(a.context)
    need(isinstance(original_context,dict),'Context object required')
    manifest_path=HERE/'SOURCES.json'
    need(sha(manifest_path)==MANIFEST_SHA,'Locked source manifest changed')
    manifest=load(manifest_path)
    need(len(manifest['modules'])==11,'Exactly eleven application sources required')
    need(len({r['module'] for r in manifest['modules']})==11,'Duplicate logical source module')
    for row in manifest['modules']:
        source=ROOT/row['source']
        need(source.is_file() and sha(source)==row['sha256'],'Written source differs: '+row['module'])
        if 'archive' in row:
            archive=ROOT/row['archive']
            need(sha(archive)==row['archive_sha256'],'Original source archive changed')
            need(source.read_bytes()==manifest['header_prefix'].encode()+archive.read_bytes(),
                'Derived source differs beyond copyright header: '+row['module'])
    bootstrap=ROOT/manifest['bootstrap']['source']
    need(sha(bootstrap)==manifest['bootstrap']['sha256'],'Pinned context bootstrap changed')
    a.out.mkdir(parents=True)
    context_path=a.out/'validated-context.json'
    subprocess.run([sys.executable,str(bootstrap),'--from-context',str(a.context.resolve()),
        '--output',str(context_path.resolve())],check=True)
    context=load(context_path)
    need(sha(Path(context['compiler']))==context['compiler_sha256'],'Actual compiler differs')
    if a.preflight_only:
        publish(a.out/'RESULT.json',{'status':'PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE',
            'modules':11,'manifest_sha256':MANIFEST_SHA,'driver_sha256':sha(Path(__file__))})
        print('PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE')
        return
    source_root=a.out/'source';source_root.mkdir()
    objects=a.out/'objects';objects.mkdir()
    logs=a.out/'logs';logs.mkdir()
    env=dict(os.environ,LEAN_PATH=str(objects.resolve())+':'+context['generic_lean_path'])
    rows=[];start=time.monotonic()
    for record in manifest['modules']:
        module=record['module'];source=source_root/(module+'.lean')
        source.write_bytes((ROOT/record['source']).read_bytes())
        target=objects/(module+'.olean');stdout=logs/(module+'.stdout');stderr=logs/(module+'.stderr')
        timer=logs/(module+'.time')
        command=[context['compiler'],'-j1','--root='+str(source_root.resolve()),'-o',
            str(target.resolve()),str(source.resolve())]
        begin=time.monotonic()
        with stdout.open('xb') as output,stderr.open('xb') as errors:
            run=subprocess.run(['/usr/bin/time','-v','-o',str(timer.resolve()),*command],
                cwd=source_root,env=env,stdout=output,stderr=errors)
        text=stdout.read_text()+'\n'+stderr.read_text()
        rss=re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',timer.read_text())
        row={'module':module,'source_sha256':record['sha256'],'returncode':run.returncode,
            'command':command,'seconds':time.monotonic()-begin,
            'peak_individual_compiler_RSS_KiB':int(rss[1]) if rss else None,
            'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr)}
        publish(logs/(module+'.receipt.json'),row)
        need(run.returncode==0 and target.is_file(),'Kernel compilation failed: '+module)
        need(not re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text,re.I),
            'Invalid compiler diagnostic: '+module)
        row['object_sha256']=sha(target);rows.append(row)
    text=(logs/'B29SourceFinal.stdout').read_text()
    axioms={name:sorted(v.strip() for v in values.split(',') if v.strip())
        for name,values in re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]",text)}
    for root in manifest['roots']:
        need(root in axioms and set(axioms[root])<={'propext','Classical.choice','Quot.sound'},
            'Missing root or unexpected axiom: '+root)
    need(manifest['audit_marker'] in text,'Missing actual numerical-provider consumption audit')
    need(sha(manifest_path)==MANIFEST_SHA,'Manifest changed during replay')
    for row in manifest['modules']:
        need(sha(ROOT/row['source'])==row['sha256'],'Source changed during replay')
    publish(a.out/'RESULT.json',{'status':'PASS_B29_KERNEL_ONLY_ELEVEN_FRESH_SOURCES_TWO_FINAL_ROOTS',
        'verification':'KERNEL_ONLY_NOT_SOURCE_FIRST_PV','rows':rows,'roots':axioms,
        'compiler_sha256':context['compiler_sha256'],'manifest_sha256':MANIFEST_SHA,
        'driver_sha256':sha(Path(__file__)),'seconds':time.monotonic()-start,
        'peak_individual_compiler_RSS_KiB':max(r['peak_individual_compiler_RSS_KiB'] or 0 for r in rows),
        'final_artifact_disk_bytes':sum(p.stat().st_size for p in a.out.rglob('*') if p.is_file()),
        'application_objects_reused':False,'original_primary_outcome_unchanged':True,
        'OOM_events':'See external owned bounded supervisor; compiler timing is not aggregate cgroup peak.'})
    print('PASS_B29_KERNEL_ONLY_ELEVEN_FRESH_SOURCES_TWO_FINAL_ROOTS')

if __name__=='__main__':
    main()

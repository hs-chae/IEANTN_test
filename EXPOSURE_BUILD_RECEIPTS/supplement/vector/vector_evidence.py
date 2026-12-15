# Copyright (c) 2026 IEANTN contributors.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: OpenAI (Codex)
"""Audit the three replay stages and reduce execution receipts to path-free evidence."""
from pathlib import Path
import argparse, hashlib, json, os, re
ALLOWED={'propext','Classical.choice','Quot.sound'}
ROOTS=['SourceVectorPNT.v1.challenge_source_'+name for name in ('pi','psi','future_pi','future_psi')]

def need(condition,label):
    if not condition: raise ValueError(label)

def digest(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for block in iter(lambda:f.read(1048576),b''): h.update(block)
    return h.hexdigest()

def encoded(x):
    return json.dumps(x,sort_keys=True,allow_nan=False,separators=(',',':')).encode()

def aggregate(x):
    return hashlib.sha256(encoded(x)).hexdigest()

def read(path):
    def pairs(v):
        d=dict(v)
        need(len(d)==len(v),'duplicate key')
        return d
    def bad(x): raise ValueError(x)
    v=json.loads(path.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)
    encoded(v)
    return v

def collect(src,base,full,preflight,pilot):
    moment=full/'fresh4486'
    records={}
    package=read(src/'SOURCE_PACKAGE_LOCK.json')['files']
    need(len(package)==len({r['path'] for r in package})==8152,'package')
    for r in package:
        f=src/r['path']
        need(f.resolve().is_relative_to(src) and f.stat().st_size==r['bytes'] and digest(f)==r['sha256'],'source')
    records['source_package_sha256']=digest(src/'SOURCE_PACKAGE_LOCK.json')
    def stage(path,key,status,count,numroots):
        receipt=path/'RECEIPT.json'
        r=read(receipt)
        need(r['status']==status,'stage status')
        if key=='base':
            need(r['source_modules']==4057 and r['completed_fresh_source_graph'],'base graph')
        if key=='moment':
            need(r['source_modules']==4486 and r['new_source_modules']==429 and r['analytic_inputs']==14,'parent')
        audits=r['audits']
        need(len(audits)==numroots and len({a['name'] for a in audits})==numroots,'selected roots')
        if key in ('base','moment'):
            lock=src/'Dependencies/moment'/('base/base' if key=='base' else '.')/'SOURCE_LOCK.json'
            need(r['source_lock_sha256']==digest(lock),'root source lock')
            need(set(read(lock)['combined_roots'if key=='base'else 'roots'])=={z['name']for z in audits},'selected declarations')
        for a in audits:
            need(a['name'] and (key=='base' or a.get('type_repr')) and set(a['axioms'])<=ALLOWED,'root audit')
        actions=r['records']
        need(len(actions)==len({a['name'] for a in actions}),'duplicate command')
        peaks=[];objects={};ext={}
        for cmd in actions:
            label=cmd['name']
            need(Path(label).name==label and cmd['exit_code']==0,'command result')
            for suffix,field in [('stdout','stdout_sha256'),('stderr','stderr_sha256'),('time','time_sha256' if key!='vector' else 'metrics_sha256')]:
                f=path/'logs'/(label+'.'+suffix)
                need(digest(f)==cmd[field],'log '+str(f))
            peaks.extend(map(int,re.findall(r'Maximum resident set size \(kbytes\):\s*(\d+)',f.read_text())))
            if 'object_sha256' in cmd:
                mod=label.removeprefix('compile-') if key=='vector' else label
                file=path/'objects'/Path(*mod.split('.')).with_suffix('.olean')
                need(not file.is_symlink() and digest(file)==cmd['object_sha256'],'object '+mod)
                source=Path(cmd['command'][cmd['command'].index('-o')-1])
                need(source.is_relative_to(src) and digest(source)==cmd['source_sha256'],'source identity '+mod)
                objects[mod]=[cmd['source_sha256'],cmd['object_sha256']]
                if 'declared_root_audits' in cmd:
                    ext[mod]=cmd['declared_root_audits']
        need(len(objects)==count,'expected proof modules')
        records[key]=dict(status=status,receipt_sha256=digest(receipt),recipe_sha256=r['reproducer_sha256'],
            seconds=r.get('seconds',r.get('elapsed_seconds')),fresh_modules=len(objects),commands=len(actions),
            source_map_sha256=aggregate({m:z[0]for m,z in objects.items()}),source_object_map_sha256=aggregate(objects),
            selected_roots=len(audits),audit_sha256=aggregate(audits),axioms=sorted(set().union(*(a['axioms'] for a in audits))),
            max_command_rss_KiB=max(peaks),logs_checked=3*len(actions))
        if key=='vector':
            expected=read(src/'EXPECTED_EXTENSION_ROOTS.json')
            # Pilot is an independent one-row trial. Solution imports the full family instead.
            name='SynergyVectorC300.Pilot'
            need(aggregate(sorted(objects))=='67d63a7ccea972d6d0b9e88567c0fd9042c187e22cd399fe99baeaa51168a5f1','118 linked modules')
            need(name not in objects and set(expected)-set(ext)=={name} and not set(ext)-set(expected),'extension inventory')
            root,=expected[name]
            need(root==name+'.execution' and pilot and not pilot.is_symlink(),'separate pilot required')
            log=pilot.read_text()
            found=re.fullmatch(r"'"+re.escape(root)+r"' depends on axioms:\s*\[([^\]]*)\]",log.strip())
            need(found and {x.strip() for x in found.group(1).split(',')}==ALLOWED,'separate trial root')
            records['standalone']={'root':root,'log_sha256':digest(pilot),'axioms':sorted(ALLOWED),'used_by_solution':False}
            for mod,proofs in ext.items():
                need(set(proofs)==set(expected[mod]) and all(set(ax)<=ALLOWED for ax in proofs.values()),mod)
            need(set(objects)==set(r['compiled_modules']) and [a['name'] for a in audits]==ROOTS,'top roots')
            need(r['exact_challenge_types_separate_environment'] and not r['solution_imports_admitted_challenge'],'type equivalence')
            need(r['source_package_lock_sha256']==records['source_package_sha256'] and r['solution_sha256']==digest(src/'Solution.lean'),'solution pin')
            need(r['parent_association']['receipt_sha256']==records['moment']['receipt_sha256'],'moment input')
            types=(path/'logs/separate-environment-exact-types.stdout').read_text().splitlines()
            need([l for l in types if l.startswith('EXACT_TYPE ')]==['EXACT_TYPE '+x for x in ROOTS],'type audit output')
            records[key].update(roots=[dict(name=a['name'],type_sha256=aggregate(a['type_repr']),axioms=a['axioms'])for a in audits],
                extension_audits=sum(map(len,ext.values())),extension_digest=aggregate(ext),solution_sha256=r['solution_sha256'],
                exact_challenge_types=True,mode=r['classification'])
        return objects
    first=stage(base,'base','PASS4057_FRESH_SOURCE_MAIN_OBSERVED_RATIONAL_ANT',4057,12234)
    added=stage(moment,'moment','PASS4486_CHAINED_SOURCE_FIRST_MOMENT_PROGRAMS_TO_STRONGER_PNT',429,2835)
    a=read(moment/'PRIOR_ASSOCIATION_BEFORE.json')
    need(a==read(moment/'PRIOR_ASSOCIATION_AFTER.json') and a['parent_receipt_sha256']==records['base']['receipt_sha256'],'base association')
    need({row['module']:[row['source_sha256'],row['object_sha256']] for row in a['objects']}==first and len(a['objects'])==4057,'base inventory')
    need(not set(first).intersection(added),'duplicate parent module')
    for mod,(_,h) in first.items():
        f=moment/'objects'/Path(*mod.split('.')).with_suffix('.olean')
        need(not f.is_symlink() and digest(f)==h,'base object copy')
    nums=read(moment/'numerics/RECEIPT.json')
    need(nums['status']=='PASS_ALL_DETERMINISTIC_C_PROPOSALS_REGENERATED_AND_SOURCE_WORD_DATA_MATCHED','numerics')
    raw=read(moment/'actual-cpp/RECEIPT.json')
    need(raw['status']=='PASS_TWO_HIGH_ONLY_MOMENT_ENTRY_ASSOCIATIONS_AND_COMPLETE_BYTE_EQUIVALENCE_NOT_FORMAL_PROOF','entries')
    proposed={z['kind']:z for z in nums['records']}
    need(len(nums['records'])==3 and set(proposed)=={'height','mass','first_moment'},'proposal set')
    entries=[('height',proposed['height'],base/'actual-cpp/output.bin')]
    entries.extend((z['name'],z,moment/'actual-cpp'/z['name']/'run.stdout')for z in raw['records'])
    native=read(full/'native-U300/RECEIPT.json')
    need(native['status']=='PASS_UNPAIRED300_CPP_BUILD_LINK_OUTPUT_ASSOCIATION_ONLY','unpaired')
    entries.extend((z['name'],z,full/'native-U300'/z['name']/'run.stdout')for z in native['records'])
    need([k for k,_,_ in entries]==['height','mass','first_moment','unpaired300'],'source set')
    programs={}
    for key,item,f in entries:
        need(f.stat().st_size==item['output_bytes']==98432 and digest(f)==item['output_sha256'],key)
        if key in proposed:need(digest(f)==proposed[key]['output_sha256'],'native output')
        if key!='height':need(item['selected_linker_sha256']=='58937fc20c21e147883b4fdaa0fc7438a8e8f2bb886cfcaa4896100ca91139e7','linker')
        programs[key]={k:item[k]for k in ('source_sha256','entry_source_sha256','binary_sha256','output_bytes','output_sha256','selected_linker_sha256','footer_sha256')if k in item}
    records['programs']=programs
    if preflight:
        print('Partial stage checks only. No final receipt generated.')
        return
    r=read(full/'RECEIPT.json')
    stage(full,'vector','PASS_PUBLIC_SOURCE_VECTOR_FOUR_EXACT_TYPES_STD3',len(r['compiled_modules']),4)
    need(records['vector']['fresh_modules']>=96 and records['vector']['extension_audits']>0,'incomplete extension')
    records['scope']='Existing conditional source-level PNT adapter only. Compiler, runtime, OS, hardware and successful IO contracts remain. No new research claim.'
    return records

if __name__=='__main__':
    ap=argparse.ArgumentParser(allow_abbrev=False)
    for arg in ['source','base','replay']:ap.add_argument(arg,type=Path)
    modes=ap.add_mutually_exclusive_group(required=True)
    modes.add_argument('--preflight',action='store_true')
    modes.add_argument('--out',type=Path)
    ap.add_argument('--pilot',type=Path)
    opt=ap.parse_args()
    if opt.out:need(not opt.out.exists(),'fresh output')
    data=collect(opt.source.resolve(),opt.base.resolve(),opt.replay.resolve(),opt.preflight,opt.pilot)
    if data:
        pending=opt.out.with_suffix('.pending')
        with pending.open('x')as fp:fp.write(json.dumps(data,sort_keys=True,indent=2,allow_nan=False)+'\n')
        os.link(pending,opt.out)
        pending.unlink()

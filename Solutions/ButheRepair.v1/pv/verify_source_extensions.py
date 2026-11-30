#!/usr/bin/python3
"""Strict supplemental provenance/reproduction gate, never a substitute for Lean.
The selected source programs are the unchanged 12k theta C and new moment C.
All acceptance checks remain active under Python -O and -OO.
"""
import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re

def need(value,message):
    if not value:
        raise ValueError(message)

def sha(path):
    need(path.is_file() and not path.is_symlink(),'Missing/aliased file '+str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'Duplicate JSON key '+key)
            result[key]=value
        return result
    def bad(value):
        raise ValueError('Nonfinite JSON '+value)
    return json.loads(path.read_bytes(),object_pairs_hook=pairs,parse_constant=bad)

def atomic(path,value):
    need(not os.path.lexists(path),'Fresh receipt required')
    temporary=path.with_name('.'+path.name+'.pending-'+str(os.getpid()))
    temporary.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n')
    os.link(temporary,path)
    temporary.unlink()

def source_bytes(path):
    text=path.read_text()
    match=re.search(r'def sourceChars\s*:\s*List Char\s*:=\s*\[(.*?)\]\s*def source\s*:',text,re.S)
    need(match is not None,'No exact source character declaration')
    body=match[1]
    numbers=re.findall(r'Char\.ofNat\s+([0-9]+)',body)
    normalized=re.sub(r'Char\.ofNat\s+[0-9]+','C',body)
    need(re.fullmatch(r'\s*C(?:\s*,\s*C)*\s*',normalized) is not None,'Unexpected character literal syntax')
    need(all(0<=int(n)<128 for n in numbers),'NonASCII unsupported source')
    return bytes(map(int,numbers))

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--study',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    study=args.study.resolve(strict=True)
    finite=study/'finite'
    repo=study/'network'
    need(not os.path.lexists(args.out),'Fresh verification directory required')
    args.out.mkdir(parents=True)
    plan=load(finite/'signed-audit-plan-v1.json')
    primary=finite/'signed-audit-work-v1/RESULT.json'
    producers=[{'receipt':str(primary),'objects':str(primary.parent/'objects'),'sha256':sha(primary)},*plan['prefixes']]
    modules={}
    accepted=[]
    for producer in producers:
        receipt=Path(producer['receipt'])
        need(sha(receipt)==producer['sha256'],'Changed producer identity')
        data=load(receipt)
        need(data['status'] in {'PASS_SELECTED_EXPLICIT_SOURCE_COMPILATION_STD3_AUDIT_NO_FULL_PV_ACCEPTANCE','PASS_FRESH_SOURCE_COLD_ORIGINAL_COUNTEREXAMPLE_NO_NATIVE_NO_NUMERIC_PREMISES','PASS_FRESH_SCOPED_LEAN_BUILD','PASS_ACTUAL_KERNEL_FIRST_LAST_BLOCK_BENCHMARKS'},'Unaccepted source producer')
        seen=set()
        for row in data['rows']:
            module=row['module']
            need(module not in seen,'Duplicate compiler module in producer')
            seen.add(module)
            source=Path(row['source'])
            source_hash=row.get('source_sha256',row.get('sha256'))
            need(sha(source)==source_hash,'Changed compiled source '+module)
            obj=Path(producer['objects'])/(module.replace('.','/')+'.olean')
            need(sha(obj)==row['object_sha256'],'Changed Lean object '+module)
            tag=module.replace('.','_')
            log_pairs={(p/(t+'.stdout'),p/(t+'.stderr')) for p in (receipt.parent,receipt.parent/'logs') for t in (tag,module) if (p/(t+'.stdout')).is_file() and (p/(t+'.stderr')).is_file()}
            need(len(log_pairs)==1,'Ambiguous or absent compiler logs '+module)
            stdout,stderr=next(iter(log_pairs))
            need(sha(stdout)==row['stdout_sha256'] and sha(stderr)==row['stderr_sha256'],'Changed compiler diagnostics')
            text=stdout.read_text()+stderr.read_text()
            need(row['returncode']==0 and re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx',text) is None,'Unaccepted Lean diagnostics')
            for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text,re.S):
                need(set(x.strip() for x in group.split(',') if x.strip()) <= {'propext','Classical.choice','Quot.sound'},'Nonstandard proof axiom')
            entry={'source':str(source),'source_sha256':source_hash,'object':str(obj),'object_sha256':row['object_sha256']}
            if module in modules:
                need(modules[module]['source_sha256']==source_hash,'Compiler identity collapsed '+module)
            else:
                modules[module]=entry
        accepted.append({'receipt':str(receipt),'sha256':sha(receipt),'rows':len(data['rows'])})
    visited=set()
    def visit(module):
        if module in visited:
            return
        need(module in modules,'Positive application import outside accepted census '+module)
        visited.add(module)
        text=Path(modules[module]['source']).read_text()
        need(re.search(r'^\s*set_option\s+debug\.skipKernelTC\s+true\b',text,re.M) is None,'Kernel disabled')
        need(re.search(r'^\s*(?:axiom|sorry)\b',text,re.M) is None,'Proof admission')
        for line in re.findall(r'^import\s+([^\n]+)',text,re.M):
            for dependency in line.split():
                if dependency in {'Mathlib','Lean','Std','Init'} or dependency.startswith(('Mathlib.','Lean.','Std.','Init.')):
                    continue
                visit(dependency)
    for root in ('ButheMomentSourceAPI','ButheThetaSignedSourceAPI'):
        visit(root)
    need('ButheRealThetaCounter' not in visited,'Negative-only theorem imported into positive API')
    need(not any(name.startswith('IEANTN.Nodes.Buthe.') for name in visited),'Refuted literature theta node reached positive source API')
    sources=[]
    for stem,relative in [('ButheTheta','buthe_theta_cells.c'),('ButheMoment','moments/prime_block_moment.c')]:
        source=repo/'Solutions/ButheRepair.v1/pv'/relative
        formal=Path(modules[stem+'Source']['source'])
        need(formal.is_relative_to(repo),'Formal source belongs to another checkout')
        raw=source_bytes(formal)
        need(raw==source.read_bytes(),'Actual C bytes differ from formal character list')
        sources.append({'source':str(source),'sha256':sha(source),'bytes':len(raw)})
    physical=load(finite/'moment-physical-v1/RESULT.json')
    need(physical['status']=='PASS_ALL_13398_PHYSICAL_SOURCE_OUTPUTS_FOUR_BUILDS','Physical exhaustive replay absent')
    need(physical['source_sha256']==sources[1]['sha256'],'Physical source mismatch')
    need(sha(Path(physical['harness']))==physical['harness_sha256'],'Changed replay harness')
    need(sha(repo/'Solutions/ButheRepair.v1/pv/moments/replay_grid.py')==physical['script_sha256'],'Changed replay script')
    csv_path=Path(physical['csv'])
    need(sha(csv_path)==physical['csv_sha256'],'Frozen grid changed')
    with csv_path.open(newline='') as stream:
        records=list(csv.DictReader(stream))
    need(len(records)==13398,'Frozen grid count changed')
    expected=[int(row['count'])*10**14+int(row['moment']) for row in records]
    need([r['name'] for r in physical['runs']]==['O0','O2','O3','UBSan'],'Four precise physical builds required')
    for row in physical['runs']:
        name=row['name'];directory=finite/'moment-physical-v1'
        need(sha(directory/name)==row['binary_sha256'],'Changed physical binary')
        output=directory/(name+'-run.stdout')
        need(sha(output)==row['stdout_sha256'],'Changed physical outputs')
        lines=output.read_text().splitlines()
        need(len(lines)==13398,'Incomplete physical output population')
        need(all(re.fullmatch(r'0|[1-9][0-9]*',x) is not None for x in lines),'Malformed physical output')
        need(list(map(int,lines))==expected,'Mismatch in exhaustive physical outputs')
    signed=(finite/'signed-audit-work-v1/ButheThetaSignedTrustAudit.stdout').read_text()
    moment=(finite/'signed-foundation-work-v1/ButheMomentTrustAudit.stdout').read_text()
    need('BUTHE_SIGNED_SOURCE_TRUST_AUDIT_PASS 4roots 126C-leaves 126signed-and209-checks' in signed,'Signed proof closure audit absent')
    need(signed.count('BUTHE_SIGNED_SOURCE_AXIOMS ')==4,'Incomplete signed root population')
    need('BUTHE_MOMENT_SOURCE_TRUST_AUDIT_PASS' in moment,'Actual moment source closure gate absent')
    need({f'ButheThetaChunk{i:03}' for i in range(126)} <= visited,'Incomplete source-execution population')
    need({f'ButheThetaSignedChunk{i}' for i in range(4)} <= visited,'Incomplete signed kernel postchecks')
    atomic(args.out/'RESULT.json',{'status':'PASS_SOURCE_EXTENSIONS_EXACT_BYTES_ALL_PRODUCERS_IMPORT_CENSUS_PHYSICAL_13398_AND_FORMAL_CLOSURE',
      'sources':sources,'selected_positive_modules':len(visited),'positive_inventory':[
        {'module':name,**modules[name]} for name in sorted(visited)],'all_producers':accepted,
      'checker_sha256':sha(Path(__file__)),'physical_rows_per_build':13398,
      'formal_signed_roots':4,'moment_source_API_roots':1,
      'kernel_only_state_postcheck_leaves':126,'actual_C_execution_prefix_leaves':126,
      'signed_onset':1000,'signed_lower_coefficient':'1/20','prime_left_upper':'209/100',
      'not_a_new_mathematical_proof_or_PV_by_itself':True})
    print('PASS_SOURCE_EXTENSIONS',len(visited),'positive modules')

if __name__=='__main__':
    main()

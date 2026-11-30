#!/usr/bin/python3
"""Export the precise checked194-module extension import closure as source only.
Does not export proof objects, private context, transcripts or unrelated sources.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

def need(value,message):
    if not value:
        raise ValueError(message)

def sha(path):
    need(path.is_file() and not path.is_symlink(),'Missing/aliased source '+str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path):
    def pairs(rows):
        result={}
        for key,value in rows:
            need(key not in result,'Duplicate JSON key')
            result[key]=value
        return result
    return json.loads(path.read_bytes(),object_pairs_hook=pairs,
      parse_constant=lambda _: (_ for _ in ()).throw(ValueError('Nonfinite JSON')))

def generic(module):
    return module in {'Mathlib','Lean','Std','Init'} or module.startswith(('Mathlib.','Lean.','Std.','Init.'))

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--study',type=Path,required=True)
    parser.add_argument('--gate',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    study=args.study.resolve(strict=True);repo=study/'network'
    gate=load(args.gate)
    need(gate['status']=='PASS_SOURCE_EXTENSIONS_EXACT_BYTES_ALL_PRODUCERS_IMPORT_CENSUS_PHYSICAL_13398_AND_FORMAL_CLOSURE','Unaccepted source gate')
    need(gate['selected_positive_modules']==194 and len(gate['positive_inventory'])==194,'Exact requested194-module inventory required')
    targets={'traces-v1':'theta_trace','post-proposals-v1':'theta_post','signed-proposals-v1':'theta_signed'}
    entries={};copied=[]
    for row in gate['positive_inventory']:
        module=row['module'];source=Path(row['source']).resolve(strict=True)
        need(module not in entries,'Duplicate compiler identity')
        need(sha(source)==row['source_sha256'],'Compiled source changed '+module)
        if source.is_relative_to(repo):
            canonical=source
        else:
            need(source.parent.parent==study/'finite' and source.parent.name in targets,
              'Source outside precisely owned regenerable Lean proposal families')
            canonical=repo/'Solutions/ButheRepair.v1/pv/generated'/targets[source.parent.name]/source.name
            canonical.parent.mkdir(parents=True,exist_ok=True)
            if canonical.exists():
                need(sha(canonical)==row['source_sha256'],'Canonical source collision')
            else:
                canonical.write_bytes(source.read_bytes())
            copied.append({'module':module,'file':str(canonical.relative_to(repo)),
              'sha256':sha(canonical)})
        imports=[]
        for line,text in enumerate(canonical.read_text().splitlines(),1):
            match=re.fullmatch(r'import\s+(.+)',text)
            if match:
                for name in match.group(1).split():
                    imports.append({'module':name,'line':line,'kind':'generic' if generic(name) else 'application'})
        entries[module]={'module':module,'file':str(canonical.relative_to(repo)),
          'sha256':sha(canonical),'imports':imports}
    need(len(copied)==134,'Expected126source traces+4old postchecks+4signed postchecks')
    for row in entries.values():
        for item in row['imports']:
            need(item['kind']=='generic' or item['module'] in entries,
              'Missing application import '+item['module'])
    order=[];active=set();seen=set()
    def visit(module):
        if module in seen:
            return
        need(module not in active,'Import cycle')
        active.add(module)
        for dep in entries[module]['imports']:
            if dep['kind']=='application':
                visit(dep['module'])
        active.remove(module);seen.add(module);order.append(module)
    for root in ['ButheMomentSourceAPI','ButheThetaSignedSourceAPI']:
        visit(root)
    need(seen==set(entries),'Gate includes source outside exact two-root closure')
    need(not args.out.exists(),'Fresh canonical map required')
    args.out.parent.mkdir(parents=True,exist_ok=True)
    payload={'schema':'ieantn-source-only-import-map-v1',
      'scope':'Exact transitive application-import closure of the two named source extension APIs, not every IEANTN declaration or the later entire global network',
      'roots':['ButheMomentSourceAPI','ButheThetaSignedSourceAPI'],'modules':194,
      'copied_generated_Lean_sources':134,'copied_proof_objects':0,'private_context_exported':False,
      'gate_sha256':sha(args.gate),'exporter_sha256':sha(Path(__file__)),
      'build_order':order,'source_map':[entries[n] for n in order],
      'regenerated_families':{
        'theta_trace':'Solutions/ButheRepair.v1/pv/generate_theta_trace.py',
        'theta_post':'Solutions/ButheRepair.v1/pv/generate_theta_post.py',
        'theta_signed':'Solutions/ButheRepair.v1/pv/generate_theta_signed.py'},
      'clean_build_rule':'Create a fresh source/object root; copy each canonical file byte-for-byte to module.replace(".","/")+".lean"; compile in build_order with only pinned Lean/Mathlib generic paths and fresh objects on LEAN_PATH. No accepted application object directory belongs on that clean LEAN_PATH.'}
    tmp=args.out.with_name('.'+args.out.name+'.pending-'+str(os.getpid()))
    tmp.write_text(json.dumps(payload,indent=2,allow_nan=False)+'\n')
    os.link(tmp,args.out);tmp.unlink()
    print('EXPORTED194_MODULE_SOURCE_MAP134_GENERATED_LEAN_FILES_ZERO_OBJECTS')

if __name__=='__main__':
    main()

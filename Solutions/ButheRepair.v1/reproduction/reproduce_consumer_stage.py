#!/usr/bin/env python3
"""Rebuild every selected consumer and numerical certificate from public source.

Prerequisite C-provider and prime-left modules must have freshly generated,
hash-pinned receipts. This stage does not run or accept those prerequisites anew.
The campaign's outer resource/sandbox guard remains mandatory for final runs.
"""
import argparse,hashlib,json,os,re,subprocess,sys
from pathlib import Path

def need(ok,message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--repository',type=Path,required=True)
    p.add_argument('--context',type=Path,required=True)
    p.add_argument('--prefixes',type=Path,required=True,
        help='JSON list of fresh prerequisite receipt/sha256/objects entries')
    p.add_argument('--out',type=Path,required=True)
    a=p.parse_args()
    need(not a.out.exists(),'Fresh output required')
    here=a.repository/'Solutions/ButheRepair.v1/reproduction'
    manifest=json.loads((here/'CONSUMER_MODULES.json').read_text())
    roots=json.loads((here/'CONSUMER_AUDIT_ROOTS.json').read_text())['roots']
    need(len(roots)==56 and len(set(roots))==56,'Wrong final audit population')
    prefixes=json.loads(a.prefixes.read_text())
    need(isinstance(prefixes,list) and prefixes,'Fresh C-provider prerequisites required')
    a.out.mkdir(parents=True)
    flags=['-O']*sys.flags.optimize if sys.flags.optimize<2 else ['-OO']
    regeneration=a.out/'regenerated'
    subprocess.run([sys.executable,*flags,str(here/'generate_fan_finite_inputs.py'),
        '--repository',str(a.repository),'--out',str(regeneration)],check=True)
    modules=[]
    for row in manifest['modules']:
        original=a.repository/row['relative_source']
        need(sha(original)==row['sha256'],'Selected public source differs')
        source=regeneration/original.name if original.parent.name=='generated' else original
        need(sha(source)==row['sha256'],'Regenerated source differs')
        modules.append({'module':row['module'],'source':str(source),'sha256':row['sha256']})
    audit=a.out/'ButheConsumerAudit.lean'
    audit.write_text('import LichtmanPomeranceActual\nimport FanFiniteActual\nimport FanScaledAbelTransfer\nimport FanBuchstabTransfer\n'+''.join('#print axioms '+name+'\n' for name in roots))
    modules.append({'module':'ButheConsumerAudit','source':str(audit),'sha256':sha(audit)})
    plan=a.out/'PLAN.json'
    plan.write_text(json.dumps({'context':str(a.context),'out':str(a.out/'build'),
        'prefixes':prefixes,'modules':modules},indent=2)+'\n')
    subprocess.run([sys.executable,*flags,str(here/'compile_consumer_manifest.py'),str(plan)],check=True)
    text=(a.out/'build/ButheConsumerAudit.stdout').read_text()
    actual=re.findall(r"'([^']+)' (?:depends on axioms:|does not depend on any axioms)",text)
    need(len(actual)==56 and set(actual)==set(roots),'Missing or wrong root audit')
    receipt={'status':'PASS_FRESH_SELECTED_CONSUMERS_AND_KERNEL_CERTIFICATES_WITH_HASH_VALIDATED_C_PROVIDER_PREFIXES',
        'compiler_receipt_sha256':sha(a.out/'build/RESULT.json'),'root_count':56,
        'module_count':len(modules),'numerical_C_provider_freshly_rebuilt_by_this_stage':False,
        'full_global_Phi_theorem':False,'source_first_PV_boundary':'C source-to-model/log words/prime count comes from explicit validated prerequisite chain; weighted postprocessing uses Lean kernel; BKLNW large-endpoint input remains literature hypothesis',
        'python_optimization':sys.flags.optimize,'runner_sha256':sha(Path(__file__)),
        'module_manifest_sha256':sha(here/'CONSUMER_MODULES.json'),'audit_population_sha256':sha(here/'CONSUMER_AUDIT_ROOTS.json')}
    temp=a.out/'RESULT.json.tmp'
    temp.write_text(json.dumps(receipt,indent=2)+'\n')
    os.replace(temp,a.out/'RESULT.json')
    print(receipt['status'],flush=True)

if __name__=='__main__':
    main()

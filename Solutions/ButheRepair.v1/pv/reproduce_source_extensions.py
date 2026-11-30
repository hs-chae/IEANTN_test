#!/usr/bin/python3
"""Rebuild both new source-first extensions and regenerate their proposals.
Needs the pinned generic environment and unchanged accepted 12k/packed dependency
banks from the whole-study reproduction. All 17 selected extension modules are
source-cold rebuilt in each mode; no selected extension object is imported early.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

def need(value,message):
    if not value:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def atomic(path,value):
    need(not path.exists(),'Fresh receipt required')
    tmp=path.with_name('.'+path.name+'.pending-'+str(os.getpid()))
    tmp.write_text(json.dumps(value,indent=2,allow_nan=False)+'\n')
    os.link(tmp,path)
    tmp.unlink()

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--study',type=Path,required=True)
    parser.add_argument('--out',type=Path,required=True)
    args=parser.parse_args()
    study=args.study.resolve(strict=True)
    finite=study/'finite';repo=study/'network';pv=repo/'Solutions/ButheRepair.v1/pv'
    need(not args.out.exists(),'Fresh reproduction directory required')
    args.out.mkdir(parents=True)
    inherited=json.loads((finite/'signed-audit-plan-v1.json').read_text())
    receipt=finite/'signed-audit-work-v1/RESULT.json'
    prefixes=[{'receipt':str(receipt),'objects':str(receipt.parent/'objects'),'sha256':sha(receipt)},*inherited['prefixes']]
    names=['ButheMomentAST','ButheMomentSource','ButheMomentExecution','ButheMomentFuel',
      'ButheMomentRelational','ButheMomentPrimeProof','ButheMomentCorrect','ButheMomentSourceAPI',
      'ButheMomentTrustAudit','ButheThetaSigned',*[f'ButheThetaSignedChunk{i}' for i in range(4)],
      'ButheThetaSignedVerified','ButheThetaSignedSourceAPI','ButheThetaSignedTrustAudit']
    selected=[]
    for name in names:
        if name.startswith('ButheMoment'):
            source=pv/'moments/lean'/(name+'.lean')
        elif name.startswith('ButheThetaSignedChunk'):
            source=finite/'signed-proposals-v1'/(name+'.lean')
        else:
            source=pv/'lean'/(name+'.lean')
        selected.append({'module':name,'source':str(source),'sha256':sha(source)})
    all_modes=[]
    for flags,label in [([], 'normal'),(['-O'],'O'),(['-OO'],'OO')]:
        dst=args.out/label;dst.mkdir();commands=[]
        def run(argv,positive=True):
            started=time.monotonic()
            cmd=['/usr/bin/python3',*flags,*map(str,argv)]
            result=subprocess.run(cmd,capture_output=True,text=True,check=False)
            commands.append({'command':cmd,'returncode':result.returncode,'seconds':time.monotonic()-started,
              'stdout':result.stdout,'stderr':result.stderr})
            need((result.returncode==0)==positive,'Unexpected command acceptance status')
            return result
        run([repo/'Solutions/RHFrontier.v1/pv/generate_frontend.py','--source',pv/'moments/prime_block_moment.c',
          '--stem','ButheMoment','--namespace','ButheRepair.MomentPV','--out',dst/'frontend'])
        run([pv/'moments/instantiate_proof_view.py','--stem','ButheMoment',
          '--namespace','ButheRepair.MomentPV','--out',dst/'proof-view'])
        run([pv/'generate_theta_signed.py','--traces',finite/'traces-v1','--out',dst/'signed'])
        count=0
        for sub,original in [('frontend',pv/'moments/lean'),('proof-view',pv/'moments/lean'),
                             ('signed',finite/'signed-proposals-v1')]:
            for source in (dst/sub).glob('*.lean'):
                need(source.read_bytes()==(original/source.name).read_bytes(),'Regenerated Lean bytes differ')
                count+=1
        need(count==9,'Exact proposal population changed')
        plan={'context':str(study/'generic-context.json'),'out':str(dst/'lean'),
          'prefixes':prefixes,'modules':selected}
        plan_path=dst/'PLAN.json';plan_path.write_text(json.dumps(plan,indent=2)+'\n')
        run([finite/'compile_selected_v2.py',plan_path])
        compiled=json.loads((dst/'lean/RESULT.json').read_text())
        need([r['module'] for r in compiled['rows']]==names,'Fresh extension proof inventory incomplete')
        run([pv/'verify_source_extensions.py','--study',study,'--out',dst/'provenance'])
        rejects=[]
        for kind,raw in [('duplicate','{"prefixes":[],"prefixes":[]}'),('nonfinite','{"prefixes":NaN}')]:
            fixture=dst/('bad-'+kind);(fixture/'finite').mkdir(parents=True)
            (fixture/'finite/signed-audit-plan-v1.json').write_text(raw)
            out=dst/('rejected-'+kind)
            result=run([pv/'verify_source_extensions.py','--study',fixture,'--out',out],False)
            need(not (out/'RESULT.json').exists(),'Malformed input published acceptance')
            need(('Duplicate JSON key' if kind=='duplicate' else 'Nonfinite JSON') in result.stderr,'Wrong rejection reason')
            rejects.append(kind)
        result=run([pv/'verify_source_extensions.py','--study',study,'--out',dst/'bad-cli','--not-a-valid-option'],False)
        need(not (dst/'bad-cli/RESULT.json').exists() and 'unrecognized arguments' in result.stderr,'Unknown CLI option not rejected')
        rejects.append('unknown-cli')
        run([pv/'moments/replay_grid.py','--csv',study/'integration/chord-scout-v1/blocks.csv',
          '--out',dst/'physical'])
        physical=json.loads((dst/'physical/RESULT.json').read_text())
        need(physical['status']=='PASS_ALL_13398_PHYSICAL_SOURCE_OUTPUTS_FOUR_BUILDS','Physical replay incomplete')
        all_modes.append({'mode':label,'commands':commands,'fresh_Lean_modules':17,
          'regenerated_Lean_proposals':9,'negative_CLI_cases':rejects,
          'proof_receipt_sha256':sha(dst/'lean/RESULT.json'),
          'physical_receipt_sha256':sha(dst/'physical/RESULT.json')})
        atomic(dst/'MODE_RESULT.json',all_modes[-1])
    atomic(args.out/'RESULT.json',{'status':'PASS_THREE_MODES_17_FRESH_EXTENSION_MODULES_9_EXACT_PROPOSALS_NINE_NEGATIVE_CLIS_AND_13398_PHYSICAL_OUTPUTS_FOUR_BUILDS',
      'modes':all_modes,'driver_sha256':sha(Path(__file__)),
      'dependency_reuse':'Explicit pinned same-study generic/12k/packed banks; each selected extension module freshly compiled in import order',
      'not_a_single_source_cold_rebuild_of_the_entire_parent_study':True})
    print('PASS_SOURCE_EXTENSION_REPRODUCTION_ALL_MODES')

if __name__=='__main__':
    main()

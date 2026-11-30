#!/usr/bin/python3
"""Instantiate the unchanged scalar-C proof template; Lean recompilation is required.
This script is a producer, never a trusted verifier. It cannot grant acceptance.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re

def fail(message):
    raise SystemExit(message)

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--stem',required=True)
    parser.add_argument('--namespace',required=True)
    parser.add_argument('--out',required=True,type=Path)
    args=parser.parse_args()
    if re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',args.stem) is None:
        fail('Invalid Lean module stem')
    if re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*(\.[A-Za-z][A-Za-z0-9_]*)*',args.namespace) is None:
        fail('Invalid Lean namespace')
    template=Path(__file__).resolve().parent/'lean'
    args.out.mkdir(parents=True,exist_ok=True)
    rows=[]
    for suffix in ('Fuel','Relational'):
        src=template/f'ButheMoment{suffix}.lean'
        original=src.read_text()
        body=original.replace('ButheMomentExecution',args.stem+'Execution')
        body=body.replace('ButheMomentFuel',args.stem+'Fuel')
        body=body.replace('ButheRepair.MomentPV.Execution',args.namespace+'.Execution')
        dst=args.out/f'{args.stem}{suffix}.lean'
        if dst.exists():
            fail('Refusing to overwrite existing destination: '+str(dst))
        dst.write_text(body)
        rows.append({'template':str(src),'template_sha256':hashlib.sha256(src.read_bytes()).hexdigest(),
          'output':str(dst),'output_sha256':hashlib.sha256(dst.read_bytes()).hexdigest(),
          'substitutions':{'module_stem':args.stem,'namespace':args.namespace}})
    receipt=args.out/'PROOF_VIEW_INSTANTIATION.json'
    if receipt.exists():
        fail('Refusing existing receipt')
    temporary=receipt.with_suffix('.tmp-'+str(os.getpid()))
    temporary.write_text(json.dumps({'status':'PRODUCED_SOURCE_REQUIRES_LEAN_COMPILATION',
      'rows':rows},indent=2)+'\n')
    temporary.replace(receipt)

if __name__=='__main__':
    main()

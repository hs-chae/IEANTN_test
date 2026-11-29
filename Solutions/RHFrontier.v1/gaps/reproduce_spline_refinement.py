#!/usr/bin/env python3
"""Regenerate the unverified search and independently enclose both objectives.

This is an external mathematical experiment, not a Lean or source-first PV run.
"""
from __future__ import annotations
import argparse
import ast
from fractions import Fraction
import hashlib
from importlib.metadata import version
import json
import os
from pathlib import Path
import platform
import re
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent

def pin(p):
    return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--source',required=True,type=Path)
    parser.add_argument('--seed',required=True,type=Path)
    parser.add_argument('--out',required=True,type=Path)
    args=parser.parse_args()
    if args.out.exists():raise ValueError('Fresh experiment output directory required')
    args.out.mkdir(parents=True)
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    commands=[]
    def run(label,command):
        wrapped=['/usr/bin/time','-v','-o',str(args.out/(label+'.resources.txt'))]+command
        start=time.monotonic()
        with (args.out/(label+'.stdout')).open('xb') as out, \
             (args.out/(label+'.stderr')).open('xb') as err:
            completed=subprocess.run(wrapped,env=env,stdout=out,stderr=err)
        receipt={'command':wrapped,'returncode':completed.returncode,'seconds':time.monotonic()-start}
        commands.append(receipt)
        (args.out/(label+'.execution.json')).write_text(json.dumps(receipt,indent=2)+'\n')
        if completed.returncode:raise ValueError('Actual child failed; preserved '+label)
    run('search',[sys.executable,'-B',str(HERE/'refine_spline_cuts.py'),'--source',str(args.source),
        '--seed',str(args.seed),'--out',str(args.out/'search'),'--iterations','600','--bfgs-first'])
    coefficients=ast.literal_eval(re.search(r'def coefficients : List ℤ :=\s*(\[[^]]+\])',
                                           args.source.read_text())[1])
    original={'normalized_integer_coefficients':coefficients,'coefficient_scale':10**9,
              'parameters':{'order':8,'mesh':14,'degree':47}}
    original_path=args.out/'ORIGINAL_CANDIDATE.json'
    original_path.write_text(json.dumps(original,indent=2)+'\n')
    for label,candidate in [('original',original_path),('new',args.out/'search/CANDIDATE.json')]:
        run(label+'-certificate',[sys.executable,'-B',str(HERE/'certify_spline_candidate.py'),
            '--candidate',str(candidate),'--out',str(args.out/(label.upper()+'_CERTIFICATE.json'))])
    old=json.loads((args.out/'ORIGINAL_CERTIFICATE.json').read_text())
    new=json.loads((args.out/'NEW_CERTIFICATE.json').read_text())
    old_ratio=old['functional_curves']['explicit4']['one_prime']
    new_ratio=new['functional_curves']['explicit4']['one_prime']
    gain=Fraction(old_ratio['lower'])-Fraction(new_ratio['upper'])
    if gain<=0:raise ValueError('No strict gain from independent continuum enclosures')
    record={'status':'PASS_EXTERNAL_CONTINUUM_RATIO_ONLY_NOT_LEAN_NOT_PV_NOT_FULL_ANT',
        'old_ratio':old_ratio,'new_ratio':new_ratio,'positive_gain_lower_exact':str(gain),
        'commands':commands,'inputs':[pin(args.source),pin(args.seed)],
        'sources':[pin(HERE/x) for x in ['refine_spline_cuts.py','certify_spline_candidate.py',
                                       'reproduce_spline_refinement.py']],
        'versions':{name:version(name) for name in ['numpy','scipy','sympy','python-flint']},
        'python':sys.version,'platform':platform.platform(),'random_seed':'none; deterministic algorithms',
        'trust':'Python/Sympy exact root isolation and Arb interval implementation are external trusted computations; no Lean certificate or source-PV claim',
        'artifacts':[pin(x) for x in sorted(args.out.rglob('*')) if x.is_file()]}
    (args.out/'RESULT.json').write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps({'status':record['status'],'gain_lower':str(gain),'new_ratio':new_ratio},indent=2))

if __name__=='__main__':
    main()

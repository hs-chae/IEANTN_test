#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Actual reproducibility CLI gates in normal, -O, and -OO Python modes.

This exercises both preflight routes and negative acceptance records without
repeating the separately accepted expensive C execution proof.
"""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--accepted-psi',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    a = ap.parse_args()
    need(not os.path.lexists(a.out),'Fresh fixture directory required')
    original = (a.accepted_psi/'RESULT.json').read_bytes()
    before = sha(a.accepted_psi/'RESULT.json')
    a.out.mkdir(parents=True)
    duplicate = a.out/'duplicate-prefix'
    duplicate.mkdir()
    (duplicate/'RESULT.json').write_bytes(original.replace(b'{',b'{"status":"duplicate",',1))
    wrong = a.out/'wrong-prefix-count'
    wrong.mkdir()
    data = json.loads(original)
    need(data['modules']==28,'Actual complete prefix required')
    data['modules']=27
    (wrong/'RESULT.json').write_text(json.dumps(data)+'\n')
    rows=[]
    for flag in ['', '-O', '-OO']:
        mode=flag.lstrip('-') or 'normal'
        cases=[('accepted',a.accepted_psi,True,None),
               ('fresh',None,True,None),
               ('duplicate',duplicate,False,'Duplicate JSON key: status'),
               ('wrong-count',wrong,False,'accepted prefix must itself be source-cold'),
               ('existing-output',a.accepted_psi,False,'Fresh output directory required')]
        for label,prefix,expected,reason in cases:
            out=a.out/(mode+'-'+label)
            if label=='existing-output':
                out.mkdir()
            command=[sys.executable]+([flag]if flag else[])+[
                str(HERE/'reproduce_finite_psi_theta.py'),'--context',str(a.context),
                '--out',str(out),'--preflight-only']
            if prefix is not None:
                command+=['--accepted-psi',str(prefix)]
            run=subprocess.run(command,text=True,capture_output=True)
            stdout=a.out/(mode+'-'+label+'.stdout')
            stderr=a.out/(mode+'-'+label+'.stderr')
            stdout.write_text(run.stdout)
            stderr.write_text(run.stderr)
            if expected:
                need(run.returncode==0 and(out/'RESULT.json').is_file(),'Valid actual CLI rejected: '+label)
                need(json.loads((out/'RESULT.json').read_text())['status']=='PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE',
                     'Preflight incorrectly promoted to proof acceptance')
            else:
                need(run.returncode!=0 and not(out/'RESULT.json').exists()and reason in run.stderr,
                     'Invalid actual CLI accepted or wrong failure route: '+label)
            rows.append(dict(mode=mode,case=label,command=command,returncode=run.returncode,
                expected_success=expected,expected_rejection=reason,
                stdout_sha256=sha(stdout),stderr_sha256=sha(stderr)))
    need(sha(a.accepted_psi/'RESULT.json')==before,'Original accepted prefix mutated')
    need(len(rows)==15,'Missing active CLI route')
    result=dict(status='PASS_ACTUAL_15_CLI_FIXTURES_NORMAL_O_OO',rows=rows,
        original_prefix_unchanged=True,driver_sha256=sha(HERE/'reproduce_finite_psi_theta.py'),
        harness_sha256=sha(Path(__file__)),mathematical_proof_acceptance=False)
    temp=a.out/'.RESULT.pending'
    temp.write_text(json.dumps(result,indent=2)+'\n')
    os.link(temp,a.out/'RESULT.json')
    temp.unlink()
    print('PASS_ACTUAL_15_CLI_FIXTURES_NORMAL_O_OO')

if __name__=='__main__':
    main()

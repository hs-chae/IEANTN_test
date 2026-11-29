#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Exercise the actual B29 CLI in normal, -O and -OO Python modes."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def need(value,message):
    if not value:
        raise ValueError(message)

def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--context',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    a=ap.parse_args()
    need(not os.path.lexists(a.out),'Fresh fixture output required')
    a.out.mkdir(parents=True)
    duplicate=a.out/'duplicate-context.json'
    duplicate.write_text('{"compiler":"first","compiler":"second"}\n')
    driver=HERE/'reproduce.py';rows=[]
    for tag,flags in [('normal',[]),('O',['-O']),('OO',['-OO'])]:
        positive=a.out/(tag+'-positive')
        base=[sys.executable,*flags,str(driver),'--context',str(a.context.resolve())]
        cases=[('positive',[*base,'--out',str(positive),'--preflight-only'],True,None),
            ('existing-output',[*base,'--out',str(positive),'--preflight-only'],False,'Fresh experiment-owned output'),
            ('duplicate-json',[sys.executable,*flags,str(driver),'--context',str(duplicate.resolve()),
                '--out',str(a.out/(tag+'-duplicate')),'--preflight-only'],False,'Duplicate JSON key'),
            ('abbreviation',[*base,'--out',str(a.out/(tag+'-abbreviation')),'--preflight'],False,'unrecognized arguments')]
        for name,cmd,passed,reason in cases:
            run=subprocess.run(cmd,text=True,capture_output=True)
            log=a.out/(tag+'-'+name+'.log');log.write_text(run.stdout+'\n'+run.stderr)
            need((run.returncode==0)==passed,'Unexpected actual CLI exit: '+tag+'/'+name)
            if reason:
                need(reason in log.read_text(),'Unexpected rejection route: '+tag+'/'+name)
            else:
                result=json.loads((positive/'RESULT.json').read_text())
                need(result['status']=='PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE','Preflight promoted as proof')
            rows.append({'mode':tag,'case':name,'command':cmd,'returncode':run.returncode,
                'expected_success':passed,'log_sha256':hashlib.sha256(log.read_bytes()).hexdigest()})
    need(len(rows)==12,'All twelve actual CLI fixtures required')
    target=a.out/'RESULT.json';temp=a.out/'RESULT.tmp'
    with temp.open('x') as stream:
        json.dump({'status':'PASS_TWELVE_ACTUAL_CLI_FIXTURES_NORMAL_O_OO','rows':rows,
            'driver_sha256':hashlib.sha256(driver.read_bytes()).hexdigest()},stream,indent=2)
        stream.write('\n')
    os.link(temp,target);temp.unlink()
    print('PASS_TWELVE_ACTUAL_CLI_FIXTURES_NORMAL_O_OO')

if __name__=='__main__':
    main()

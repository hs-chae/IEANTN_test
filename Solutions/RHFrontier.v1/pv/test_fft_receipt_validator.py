#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Actual CLI rejection tests, every strict-JSON route and Python optimization mode."""
import argparse,hashlib,json,os,subprocess,sys,tempfile
from pathlib import Path

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--accepted-run',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required');a.out.mkdir(parents=True);validator=Path(__file__).with_name('verify_population_fft.py');names=['PLAN.json','RESULT.json','CANDIDATE.json','AXIOM_AUDIT.json'];originals={name:(a.accepted_run/name).read_bytes()for name in names};rows=[]
    for mode in [[],['-O'],['-OO']]:
        for name in names:
            for mutation,text,expected in [('duplicate','{"duplicate":0,"duplicate":1}','duplicate JSON key'),('nonfinite','{"bad":NaN}','nonfinite JSON')]:
                with tempfile.TemporaryDirectory(prefix='validator-owned-',dir=a.out)as tmp:
                    run=Path(tmp)/'run';run.mkdir()
                    for target,data in originals.items():(run/target).write_bytes(data)
                    (run/name).write_text(text);out=Path(tmp)/'receipt.json';command=[sys.executable,*mode,'-B',str(validator),'--run',str(run),'--out',str(out)];result=subprocess.run(command,capture_output=True,text=True);need(result.returncode!=0 and not out.exists(),'malformed data accepted');need(expected in result.stderr,'wrong rejection route');rows.append({'mode':mode,'route':name,'mutation':mutation,'returncode':result.returncode,'stderr_sha256':hashlib.sha256(result.stderr.encode()).hexdigest()})
    result={'status':'PASS_24_ACTUAL_CLI_MALFORMED_JSON_REJECTIONS_NO_PROOF_CLAIM','validator_sha256':sha(validator),'driver_sha256':sha(Path(__file__)),'accepted_input_hashes':{name:hashlib.sha256(data).hexdigest()for name,data in originals.items()},'rows':rows};temporary=a.out/'.RESULT.pending';temporary.write_text(json.dumps(result,indent=2)+'\n');os.link(temporary,a.out/'RESULT.json');temporary.unlink();print(result['status'])
if __name__=='__main__':main()

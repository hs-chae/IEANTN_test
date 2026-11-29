#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Actual normal/-O/-OO source-cold CLI acceptance and strict-JSON rejection tests."""
import argparse,hashlib,json,os,subprocess,sys
from pathlib import Path

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--context',type=Path,required=True);ap.add_argument('--manifest',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required');a.out.mkdir(parents=True);driver=Path(__file__).with_name('reproduce_population_source.py');rows=[]
    for index,mode in enumerate([[],['-O'],['-OO']]):
        for case in ['valid','duplicate','nonfinite','wrong_hash']:
            manifest=a.manifest
            if case in ['duplicate','nonfinite']:
                manifest=a.out/(str(index)+'-'+case+'.json');manifest.write_text('{"x":0,"x":1}'if case=='duplicate'else'{"x":NaN}')
            digest=sha(manifest)if case!='wrong_hash'else'0'*64;out=a.out/(str(index)+'-'+case);command=[sys.executable,*mode,'-B',str(driver),'--context',str(a.context),'--manifest',str(manifest),'--manifest-sha256',digest,'--out',str(out),'--preflight-only'];result=subprocess.run(command,capture_output=True,text=True)
            if case=='valid':
                need(result.returncode==0 and(out/'RESULT.json').is_file(),'valid source-cold preflight rejected');receipt=json.loads((out/'RESULT.json').read_text());need(receipt['status']=='PREFLIGHT_SOURCE_IMPORT_INVENTORY_ONLY_NO_PROOF_ACCEPTANCE','wrong preflight classification')
            else:
                expected={'duplicate':'duplicate JSON key','nonfinite':'nonfinite JSON','wrong_hash':'manifest identity changed'}[case];need(result.returncode!=0 and not out.exists()and expected in result.stderr,'malformed source manifest accepted or wrong route')
            rows.append({'mode':mode,'case':case,'returncode':result.returncode,'stdout_sha256':hashlib.sha256(result.stdout.encode()).hexdigest(),'stderr_sha256':hashlib.sha256(result.stderr.encode()).hexdigest()})
    value={'status':'PASS_12_ACTUAL_SOURCE_COLD_CLI_PREFLIGHT_AND_REJECTION_TESTS_NO_PROOF_CLAIM','driver_sha256':sha(driver),'manifest_sha256':sha(a.manifest),'rows':rows};tmp=a.out/'.RESULT.pending';tmp.write_text(json.dumps(value,indent=2)+'\n');os.link(tmp,a.out/'RESULT.json');tmp.unlink();print(value['status'])
if __name__=='__main__':main()

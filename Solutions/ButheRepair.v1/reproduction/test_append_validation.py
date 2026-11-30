#!/usr/bin/python3
"""Exercise actual positive and incomplete-stage resume CLIs in all Python modes.
No application compiler/big numerical bank is invoked by these negative controls.
"""
import argparse,hashlib,json,subprocess
from pathlib import Path

def need(value,message):
    if not value:raise ValueError(message)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser(allow_abbrev=False);p.add_argument('--repository',type=Path,required=True)
    p.add_argument('--context',type=Path,required=True);p.add_argument('--manifest',type=Path,required=True)
    p.add_argument('--out',type=Path,required=True);a=p.parse_args();need(not a.out.exists(),'Fresh test directory required');a.out.mkdir(parents=True)
    runner=Path(__file__).resolve().parent/'reproduce_all_v2.py';data=json.loads(a.manifest.read_text());context=json.loads(a.context.read_text());rows=[]
    for flags,label in [([], 'normal'),(['-O'],'O'),(['-OO'],'OO')]:
        base=['/usr/bin/python3',*flags,str(runner),'--repository',str(a.repository),'--context',str(a.context),'--manifest',str(a.manifest)]
        valid=a.out/(label+'-valid');q=subprocess.run([*base,'--out',str(valid),'--validate-only'],capture_output=True,text=True)
        need(q.returncode==0,'Valid input CLI failed: '+q.stderr)
        rows.append({'mode':label,'route':'valid-current-role-compatible-manifest','returncode':0})
        fixture=a.out/(label+'-incomplete-resume');(fixture/'history').mkdir(parents=True);(fixture/'regeneration').mkdir()
        (fixture/'regeneration/RESULT.json').write_text('{"status":"INCOMPLETE_TEST_FIXTURE"}\n')
        h=sha(a.manifest);(fixture/'history'/('manifest-'+h+'.json')).write_bytes(a.manifest.read_bytes())
        (fixture/'STARTED.json').write_text(json.dumps({'compiler_sha256':context['compiler_sha256'],'context_sha256':sha(a.context),'manifest_sha256':h}))
        q=subprocess.run([*base,'--out',str(fixture),'--resume'],capture_output=True,text=True)
        need(q.returncode!=0 and not(fixture/'RESULT.json').exists()and'Wrong regeneration stage'in q.stderr,'Resume skipped unfinished numerical stage')
        need(not list((fixture/'receipts').glob('*.json')),'Rejected numerical stage reached application compilation')
        # Only duplicate source fixtures created above are cleanup targets.
        for row in data['sources']:
            path=fixture/'source'/(row['module'].replace('.','/')+'.lean');need(sha(path)==row['sha256'],'Unexpected cleanup target');path.unlink()
        for asset in data['compile_time_source_assets']:
            path=fixture/'source'/asset['snapshot_file'];need(sha(path)==asset['sha256'],'Unexpected source asset cleanup target');path.unlink()
        for path in sorted((fixture/'source').rglob('*'),reverse=True):
            if path.is_dir():path.rmdir()
        (fixture/'source').rmdir();(fixture/'resume-rejection.stderr').write_text(q.stderr)
        rows.append({'mode':label,'route':'resume-with-unaccepted-numerical-stage','returncode':q.returncode,
          'no_proof_acceptance':True,'verified_regenerable_duplicate_sources_removed':len(data['sources'])})
    (a.out/'RESULT.json').write_text(json.dumps({'status':'PASS_THREE_ACTUAL_V2_CLI_MODES_AND_RESUME_STAGE_REJECTION_CONTROLS','rows':rows,
      'runner_sha256':sha(runner),'test_driver_sha256':sha(Path(__file__)),'large_numerical_bank_not_repeated':True},indent=2)+'\n')
    print('PASS v2actualCLI3modes+resume-stage-rejections')
if __name__=='__main__':main()

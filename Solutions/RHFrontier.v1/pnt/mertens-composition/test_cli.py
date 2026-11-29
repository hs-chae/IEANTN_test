#!/usr/bin/env python3
from pathlib import Path
import argparse,json,subprocess,sys,shutil,hashlib
HERE=Path(__file__).resolve().parent

def need(v,m):
 if not v:raise ValueError(m)
def main():
 p=argparse.ArgumentParser(allow_abbrev=False);p.add_argument('--context',type=Path,required=True);p.add_argument('--full-run',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args();need(not a.out.exists(),'Fresh CLI output required');a.out.mkdir(parents=True);rows=[]
 for mode,flags in [('normal',[]),('O',['-O']),('OO',['-OO'])]:
  for case in ['preflight','source-hash','duplicate-lock','abbreviated-option','existing-output']:
   package=HERE
   if case in ['source-hash','duplicate-lock']:
    package=a.out/(mode+'-'+case+'-package');package.mkdir()
    for name in ['reproduce.py','bootstrap_context.py','SOURCE_LOCK.json','CURRENT_STUDY_PROVIDER_ASSOCIATION.json']:
     shutil.copyfile(HERE/name,package/name)
    shutil.copytree(HERE/'source',package/'source')
    if case=='source-hash':
     q=package/'source/FiniteMertensActual.lean';q.write_text(q.read_text()+'\n--unacceptedsourcechange\n')
    else:
     q=package/'SOURCE_LOCK.json';s=q.read_text();q.write_text(s[:-2]+',"schema":999}\n')
   out=a.out/(mode+'-'+case+'-run')
   if case=='existing-output':out.mkdir()
   cmd=[sys.executable,*flags,str(package/'reproduce.py'),'--context',str(a.context),'--full-run',str(a.full_run),'--out',str(out),'--preflight-only']
   if case=='abbreviated-option':cmd[cmd.index('--context')]='--cont'
   r=subprocess.run(cmd,capture_output=True,text=True)
   (a.out/(mode+'-'+case+'.stdout')).write_text(r.stdout);(a.out/(mode+'-'+case+'.stderr')).write_text(r.stderr)
   if case=='preflight':need(r.returncode==0 and json.loads((out/'RESULT.json').read_text())['status']=='PREFLIGHT_ONLY_NO_PROOF_ACCEPTANCE','Positive CLI failed')
   else:need(r.returncode!=0 and not(out/'RESULT.json').exists(),'Invalid CLI accepted '+mode+'/'+case)
   rows.append({'mode':mode,'case':case,'returncode':r.returncode,'expected_acceptance':case=='preflight','stdout_sha256':hashlib.sha256(r.stdout.encode()).hexdigest(),'stderr_sha256':hashlib.sha256(r.stderr.encode()).hexdigest()})
 result={'status':'PASS_15_ACTUAL_COMPOSITION_CLI_ROUTES_ALL_OPTIMIZATION_MODES','rows':rows,'proof_acceptance_inferred':False};(a.out/'RESULT.json').write_text(json.dumps(result,indent=2)+'\n');print(result['status'])
if __name__=='__main__':main()

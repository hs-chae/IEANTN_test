#!/usr/bin/python3
"""Proof-validity control: valid declarations pass; an ill-typed proof is rejected.
Controls live outside the accepted mathematical source map. No bypass is enabled.
"""
import argparse,hashlib,json,os,re,subprocess,time
from pathlib import Path

def need(value,message):
    if not value:raise ValueError(message)
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def main():
    p=argparse.ArgumentParser(allow_abbrev=False);p.add_argument('--context',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
    context=json.loads(a.context.read_text());compiler=Path(context['compiler']).resolve(strict=True)
    need(sha(compiler)==context['compiler_sha256'],'Pinned compiler changed');need(not a.out.exists(),'Fresh control directory required');a.out.mkdir(parents=True)
    rows=[];environment=dict(os.environ,LEAN_PATH=context['generic_lean_path']);environment.pop('LEAN_SRC_PATH',None)
    for label,prop,good,extra in [('valid_default','True',True,[]),('invalid_default','False',False,[]),
      ('valid_explicit_false','True',True,['-Ddebug.skipKernelTC=false']),('invalid_explicit_false','False',False,['-Ddebug.skipKernelTC=false'])]:
        source=a.out/(label+'.lean');obj=a.out/(label+'.olean')
        source.write_text('import Lean\nopen Lean Elab Command\nrun_cmd do\n'+
          '  if debug.skipKernelTC.get (← getOptions) then throwError "Kernel checking is disabled"\n'+
          '  logInfo "KERNEL_CHECKING_ENABLED"\n'+
          '  liftCoreM <| addDecl (.thmDecl {\n'+
          '    name := `KernelProofValidityControl\n    levelParams := []\n'+
          '    type := mkConst ``'+prop+'\n    value := mkConst ``True.intro\n  })\n'+
          '#print axioms KernelProofValidityControl\n')
        cmd=['/usr/bin/time','-v','-o',str(a.out/(label+'.time')),str(compiler),'-j1',*extra,'--root='+str(a.out),'-o',str(obj),str(source)]
        tick=time.monotonic();q=subprocess.run(cmd,capture_output=True,text=True,env=environment,check=False,cwd=a.out)
        (a.out/(label+'.stdout')).write_text(q.stdout);(a.out/(label+'.stderr')).write_text(q.stderr)
        text=q.stdout+q.stderr;need('KERNEL_CHECKING_ENABLED'in text,'Control did not reach actual kernel-check option probe')
        if good:need(q.returncode==0 and obj.is_file() and 'sorryAx'not in text,'Valid addDecl control failed')
        else:
            need(q.returncode!=0 and not obj.exists(),'Ill-typed proof reached accepted object')
            need('type mismatch'in text.lower()or 'type of declaration'in text.lower()or 'type error'in text.lower(),'Negative control failed before intended kernel check')
        rows.append({'case':label,'expected_acceptance':good,'returncode':q.returncode,'command':cmd,'seconds':time.monotonic()-tick,
          'source_sha256':sha(source),'stdout_sha256':sha(a.out/(label+'.stdout')),'stderr_sha256':sha(a.out/(label+'.stderr')),
          'object_sha256':sha(obj)if obj.exists()else None})
    result={'status':'PASS_VALID_AND_ILL_TYPED_DECLARATION_CONTROLS_DEFAULT_AND_EXPLICIT_KERNEL_CHECKS',
      'compiler_sha256':sha(compiler),'rows':rows,'controls_excluded_from_mathematical_source_map':True,
      'no_kernel_bypass_was_enabled':True,'runner_sha256':sha(Path(__file__))}
    temporary=a.out/'RESULT.tmp';temporary.write_text(json.dumps(result,indent=2)+'\n');temporary.replace(a.out/'RESULT.json');print(result['status'])
if __name__=='__main__':main()

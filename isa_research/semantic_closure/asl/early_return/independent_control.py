#!/usr/bin/env python3
"""Compare real ASLi and EAC1 runtime dispatch on a parenthesized tuple complement."""
from collections import Counter
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE=Path(__file__).resolve().parent

def run(interp,out):
    stage=out/'independent'; src=stage/'asllib';source=HERE/'independent_control.asl'; main=HERE/'independent_main.asl'
    eac=src/'_build/default/aslref.exe';args=['-0',source,'-1',main]
    clean=subprocess.run([eac,*args],text=True,capture_output=True,check=True)
    expected=['1','2','12','1','2','12','7','7','8','8']
    if clean.stdout.splitlines()!=expected or clean.stderr: raise ValueError(clean)
    path=src/'Interpreter.ml'; data=path.read_text()
    marker='and eval_stmt (env : env) (s : stmt) : stmt_eval_type =\n'
    instrumentation='''    (match s.desc with
    | S_Return rhs when Filename.basename s.pos_start.pos_fname = "independent_control.asl" ->
        let kind = match rhs with None -> "void" | Some {desc=E_Tuple es; _} -> "tuple:" ^ string_of_int (List.length es) | Some _ -> "one" in
        Printf.eprintf "RETURN %d %s\\n%!" s.pos_start.pos_lnum kind
    | _ -> ());
'''
    if data.count(marker)!=1:raise ValueError('EAC1 evaluator changed')
    # This generated checkout is exclusively owned by one verifier invocation.
    # Restore its original source after the instrumented native run.
    try:
        path.write_text(data.replace(marker,marker+instrumentation))
        subprocess.run(['dune','build','-j','2','--root','.','./aslref.exe'],cwd=src,check=True,capture_output=True)
        traced=subprocess.run([eac,*args],text=True,capture_output=True,check=True)
    finally: path.write_text(data)
    if traced.stdout!=clean.stdout: raise ValueError('changed EAC1 results')
    ddi=Counter()
    for l in traced.stderr.splitlines():
        m=re.fullmatch(r'RETURN (\d+) (\S+)',l)
        if not m: raise ValueError(l)
        ddi[(int(m[1]),m[2])]+=1
    cmds=['Visits = 0;','FlatPair()','Visits','Visits = 0;','NestedPair()','Visits',
          'Visits = 0;','ImmediateExit(TRUE)','Visits','Visits = 0;','ImmediateExit(FALSE)','Visits',':quit','']
    expected_legacy=['(1, 2)','12','(1, 2)','12','7','7','8','8']; trace=stage/'legacy-control.trace';trace.unlink(missing_ok=True)
    def native(exe,env=None):return subprocess.run([exe,source],cwd=interp,text=True,input='\n'.join(cmds),capture_output=True,check=True,env=env)
    plain=native(interp/'asli');instrumented=native(out/'native/traced.native',{**os.environ,'ASL_RETURN_TRACE':str(trace)})
    if plain.stdout!=instrumented.stdout or plain.stderr or instrumented.stderr or plain.stdout.split('Type :? for help\n')[-1].splitlines()!=expected_legacy:raise ValueError(plain)
    legacy=Counter()
    for l in trace.read_text().splitlines():
        m=re.match(r'(\S+)\tfile "([^"]+)" line (\d+)',l)
        if not m:raise ValueError(l)
        if m[2]==str(source):legacy[int(m[3]),m[1]]+=1
    def counts(c):return [dict(line=n,ast=k,evaluations=v) for (n,k),v in sorted(c.items())]
    if counts(ddi)==counts(legacy):raise ValueError('missing grouped-tuple distinction')
    unit=stage/'unit.asl';unit.write_text('() UnitBare()\n    return;\n')
    unit_main=stage/'unit-main.asl'; unit_main.write_text('func main() => integer\nbegin\n  UnitBare();\n  println(17);\n  return 0;\nend;\n')
    proc=subprocess.run([eac,'--type-check-strict','-0',unit,'-1',unit_main],text=True,capture_output=True,check=True)
    unit_main.write_text(unit_main.read_text().replace('  UnitBare();','  let y = UnitBare();'))
    expr=subprocess.run([eac,'--type-check-strict','-0',unit,'-1',unit_main],text=True,capture_output=True)
    if proc.stdout.strip()!='17' or proc.stderr or expr.returncode==0 or 'No subprogram declaration matches the invocation: UnitBare()' not in expr.stdout+expr.stderr:raise ValueError((proc,expr))
    return dict(unit_header='accepted procedure',unit_statement_call='17',unit_expression_call='no matching function',legacy_values=expected_legacy,eac1_values=expected,legacy_dispatch=counts(legacy),eac1_dispatch=counts(ddi))

if __name__=='__main__':print(json.dumps(run(*[Path(x).resolve() for x in sys.argv[1:]]),indent=2))

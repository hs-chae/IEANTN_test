#!/usr/bin/env python3
"""Compile and execute unchanged numerical source; all acceptance uses explicit checks."""
import argparse, hashlib, json, shutil, subprocess, time
from pathlib import Path

def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def require(p, m):
    if not p: raise RuntimeError(m)
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--source',type=Path,required=True)
    ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--expected',required=True)
    args=ap.parse_args()
    require(not args.out.exists(),'fresh output directory required')
    args.out.mkdir(parents=True)
    source=args.source.resolve(); source_hash=sha(source)
    compiler=Path(shutil.which('gcc')).resolve()
    version=subprocess.run([str(compiler),'--version'],check=True,capture_output=True,text=True).stdout
    rows=[]
    for label,flags in [('O0',['-O0']),('O2',['-O2']),('O3',['-O3']),('UBSan',['-O2','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
        binary=args.out/label
        command=[str(compiler),'-std=c11','-Wall','-Wextra','-Werror',*flags,str(source),'-o',str(binary)]
        build=subprocess.run(command,capture_output=True,text=True)
        (args.out/(label+'.compile.stdout')).write_text(build.stdout)
        (args.out/(label+'.compile.stderr')).write_text(build.stderr)
        require(build.returncode==0,'compilation failed '+label)
        start=time.monotonic()
        run_command=['/usr/bin/time','-v','-o',str(args.out/(label+'.time')),str(binary)]
        run=subprocess.run(run_command,capture_output=True)
        elapsed=time.monotonic()-start
        (args.out/(label+'.stdout')).write_bytes(run.stdout)
        (args.out/(label+'.stderr')).write_bytes(run.stderr)
        require(run.returncode==0,'execution failed '+label)
        require(run.stdout==args.expected.encode('ascii')+b'\n','unexpected output '+label)
        require(not run.stderr,'stderr output '+label)
        rows.append(dict(case=label,compile_command=command,run_command=run_command,seconds=elapsed,returncode=run.returncode,binary_sha256=sha(binary),stdout_sha256=hashlib.sha256(run.stdout).hexdigest()))
    require(sha(source)==source_hash,'source changed')
    receipt=dict(status='ACTUAL_C_FOUR_BUILDS_PASS_NOT_A_LEAN_PROOF',source=str(source),source_sha256=source_hash,compiler=str(compiler),compiler_sha256=sha(compiler),compiler_version=version,expected_stdout=args.expected+'\n',rows=rows)
    temporary=args.out/'RESULT.tmp'
    temporary.write_text(json.dumps(receipt,indent=2)+'\n'); temporary.rename(args.out/'RESULT.json')
    print(json.dumps({'status':receipt['status'],'source_sha256':source_hash,'cases':len(rows)}))
if __name__=='__main__':main()

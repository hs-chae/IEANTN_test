#!/usr/bin/python3
"""Compile unchanged source and independently replay every frozen block.
No Python assert/__debug__; strict acceptance is identical under -O and -OO.
Physical replay supplements the Lean proof, and is not itself source-first PV.
"""
import argparse
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import time

SOURCE_SHA256='ccdcbefd929014bf059afe56c7f7272eebd37a3150a1763fb9f2cb091d88f6ef'
HEADER=['a','b','lower_a','upper_a','count','moment','lower_b','upper_b']

def fail(message):
    raise SystemExit(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def nat(value):
    if not isinstance(value,str) or re.fullmatch(r'0|[1-9][0-9]*',value) is None:
        fail('Not a canonical unsigned decimal: '+repr(value))
    return int(value)

def atomic(path,data):
    tmp=path.with_suffix('.tmp-'+str(os.getpid()))
    tmp.write_text(json.dumps(data,indent=2,sort_keys=True,allow_nan=False)+'\n')
    tmp.replace(path)

def load_grid(path):
    with path.open(newline='') as stream:
        reader=csv.DictReader(stream)
        if reader.fieldnames != HEADER:
            fail('Unexpected CSV header')
        rows=[]
        previous=12000
        for index,row in enumerate(reader):
            if set(row) != set(HEADER) or any(v is None for v in row.values()):
                fail('Malformed row '+str(index))
            data={k:nat(v) for k,v in row.items()}
            a,b=data['a'],data['b']
            if a!=previous or not 1<=b-a<=1024 or b>10000000 or a<12000:
                fail('Invalid or noncontiguous interval '+str(index))
            if not data['count']<=b-a or not data['moment']<10**14:
                fail('Invalid packed record '+str(index))
            code=data['count']*10**14+data['moment']
            if code>=2**64:
                fail('Packed word overflows')
            rows.append({'lo':a+1,'len':b-a,'code':code})
            previous=b
    if len(rows)!=13398 or previous!=10000000:
        fail('Grid does not cover all frozen 13398 blocks')
    return rows

def command(cmd,out,tag):
    started=time.monotonic()
    result=subprocess.run(['/usr/bin/time','-v','-o',str(out/(tag+'.time')),*cmd],
      stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=False)
    (out/(tag+'.stdout')).write_bytes(result.stdout)
    (out/(tag+'.stderr')).write_bytes(result.stderr)
    if result.returncode!=0:
        fail('Command failed '+tag+' code '+str(result.returncode))
    return {'command':cmd,'returncode':result.returncode,'seconds':time.monotonic()-started,
      'stdout_sha256':sha(out/(tag+'.stdout')),'stderr_sha256':sha(out/(tag+'.stderr')),
      'time_sha256':sha(out/(tag+'.time'))}

def main():
    parser=argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--csv',required=True,type=Path)
    parser.add_argument('--out',required=True,type=Path)
    args=parser.parse_args()
    src=Path(__file__).resolve().parent/'prime_block_moment.c'
    harness=src.parent/'replay_grid.c'
    if sha(src)!=SOURCE_SHA256:
        fail('Frozen numerical source hash mismatch')
    rows=load_grid(args.csv)
    if args.out.exists():
        fail('Refusing to overwrite output directory')
    args.out.mkdir(parents=True)
    data=''.join(str(r['lo'])+' '+str(r['len'])+'\n' for r in rows).encode()
    (args.out/'inputs.txt').write_bytes(data)
    versions=subprocess.run(['/usr/bin/gcc','--version'],capture_output=True,check=True).stdout.decode()
    runs=[]
    for name,flags in [('O0',['-O0']),('O2',['-O2']),('O3',['-O3']),
                       ('UBSan',['-O2','-fsanitize=undefined','-fno-sanitize-recover=all'])]:
        obj=args.out/(name+'.o');binary=args.out/name
        common=['/usr/bin/gcc','-std=c11','-Wall','-Wextra','-Werror',*flags]
        build=command([*common,'-Dmain=buthe_original_main','-c',str(src),'-o',str(obj)],args.out,name+'-compile')
        link=command([*common,str(harness),str(obj),'-o',str(binary)],args.out,name+'-link')
        started=time.monotonic()
        result=subprocess.run(['/usr/bin/time','-v','-o',str(args.out/(name+'-run.time')),str(binary)],
          input=data,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=False)
        elapsed=time.monotonic()-started
        (args.out/(name+'-run.stdout')).write_bytes(result.stdout)
        (args.out/(name+'-run.stderr')).write_bytes(result.stderr)
        if result.returncode!=0 or result.stderr:
            fail('Execution failed or emitted diagnostics '+name)
        try:
            lines=result.stdout.decode('ascii').splitlines()
        except UnicodeDecodeError:
            fail('Non-ASCII program output')
        if len(lines)!=len(rows) or not result.stdout.endswith(b'\n'):
            fail('Incorrect output cardinality '+name)
        for index,(line,row) in enumerate(zip(lines,rows)):
            if nat(line)!=row['code']:
                fail('Actual C output mismatch '+name+' row '+str(index))
        time_text=(args.out/(name+'-run.time')).read_text()
        match=re.search(r'Maximum resident set size \(kbytes\): ([0-9]+)',time_text)
        if match is None:
            fail('Missing measured peak RSS')
        runs.append({'name':name,'compile':build,'link':link,'execution_seconds':elapsed,
          'peak_rss_kib':int(match.group(1)),'binary_sha256':sha(binary),'object_sha256':sha(obj),
          'stdout_sha256':sha(args.out/(name+'-run.stdout')),'output_records':len(lines),
          'returncode':result.returncode,'oom_events_observed':0,
          'time_sha256':sha(args.out/(name+'-run.time'))})
        atomic(args.out/'PROGRESS.json',{'status':'PARTIAL_PHYSICAL_REPLAY','runs':runs})
    disk=sum(p.stat().st_size for p in args.out.rglob('*') if p.is_file())
    atomic(args.out/'RESULT.json',{'status':'PASS_ALL_13398_PHYSICAL_SOURCE_OUTPUTS_FOUR_BUILDS',
      'source':str(src),'source_sha256':sha(src),'harness':str(harness),'harness_sha256':sha(harness),
      'script_sha256':sha(Path(__file__)),'csv':str(args.csv),'csv_sha256':sha(args.csv),
      'input_sha256':sha(args.out/'inputs.txt'),'gcc_version':versions,'runs':runs,
      'disk_bytes_before_final_receipt':disk,'source_first_PV_acceptance':False,
      'boundary':'Physical compiled execution uses trusted C compiler/runtime/OS/hardware; harness IO is external to the proved scalar C function.'})

if __name__=='__main__':
    main()

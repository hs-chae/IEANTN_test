#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors. Apache-2.0; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Physical regression of actual unchanged C converter; NOT a Lean proof/PV."""
import argparse,ctypes,hashlib,json,os,random,shutil,subprocess,time
from pathlib import Path

def need(ok,message):
    if not ok:raise ValueError(message)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    ap=argparse.ArgumentParser(allow_abbrev=False);ap.add_argument('--source',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();need(not os.path.lexists(a.out),'fresh output required');a.out.mkdir(parents=True)
    source=a.source.resolve();source_sha=sha(source);gcc=Path(shutil.which('gcc')).resolve();seed=20261128;rng=random.Random(seed);base=10**9;maximum=2**64-1
    values=[0,1,base-1,base,10**18-1,10**18,10**18+1,maximum-1,maximum,maximum+1,19*10**18,base**6-1]
    values += [rng.randrange(0,2**65)for _ in range(10000)]
    values += [rng.randrange(0,base**6)for _ in range(10000)]
    rows=[];start=time.monotonic()
    for label,flags in [('O0',['-O0']),('O2',['-O2']),('O3',['-O3'])]:
        binary=a.out/(label+'.so');command=[str(gcc),'-std=c11','-Wall','-Wextra','-Werror','-fPIC','-shared','-Dmain=population_original_main',*flags,str(source),'-o',str(binary)];subprocess.run(command,check=True,capture_output=True)
        function=ctypes.CDLL(str(binary)).convert_bound;function.argtypes=[ctypes.POINTER(ctypes.c_uint64),ctypes.c_uint64];function.restype=ctypes.c_uint64
        digest=hashlib.sha256()
        for value in values:
            digits=[(value//base**j)%base for j in range(6)];array=(ctypes.c_uint64*6)(*digits);actual=int(function(array,6));expected=value if value<=maximum else maximum;need(actual==expected,'converter mismatch '+str(value));need(list(array)==digits,'source modified input');digest.update(actual.to_bytes(8,'little'))
        rows.append({'case':label,'command':command,'library_sha256':sha(binary),'cases':len(values),'output_digest_sha256':digest.hexdigest()})
    need(sha(source)==source_sha,'C source changed');result={'status':'PASS_PHYSICAL_CONVERTER_REGRESSION_ONLY_NOT_PV','source_sha256':source_sha,'compiler_sha256':sha(gcc),'seed':seed,'cases_per_build':len(values),'seconds':time.monotonic()-start,'rows':rows,'formal_contract_domain':'six normalized base1e9 digits; full mathematical proof is separate'}
    temporary=a.out/'.RESULT.pending';temporary.write_text(json.dumps(result,indent=2)+'\n');os.link(temporary,a.out/'RESULT.json');temporary.unlink();print(result['status'])
if __name__=='__main__':main()

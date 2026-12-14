#!/usr/bin/env python3
"""Run actual original X and unpack declarations, retaining every reached return position."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import xml.etree.ElementTree as ET

from inventory import historical_spelling

ENVIRONMENT = '''type FPCRType is (bit FZ, bit FZ16, bit AHP)
FPCRType InControl;
integer DenormCalls;
FPProcessException(FPExc exc, FPCRType fpcr)
    DenormCalls = DenormCalls + 1;
array bits(64) _R[0..31];
'''
DRIVER = '''bits(64) Read(integer n)
    return X[n];
(FPType,bit,integer,integer) Capture(bits(64) operand)
    DenormCalls = 0;
    (kind, sign, value) = FPUnpack(operand, InControl);
    return (kind,sign,(if value < 0.0 then -1 elsif value > 0.0 then 1 else 0),DenormCalls);
'''


def run(interp, xml, out):
    root=ET.parse(xml); originals={p.get('name').split('/')[-1]:''.join(p.find('pstext').itertext()) for p in root.iter('ps')}
    names=['FPType','FPExc','X','FPUnpackBase','FPUnpack']; chunks=[]; locations={}; line=1
    def append(name,text):
        nonlocal line
        text=text.rstrip()+'\n';chunks.append(text)
        for j in range(len(text.splitlines())): locations[line+j]=(name,j+1)
        line+=len(text.splitlines())
    for name in names[:2]: append(name, originals[name])
    append('PE',ENVIRONMENT)
    for name in names[2:]: append(name,'\n'.join(historical_spelling(s) for s in originals[name].splitlines()))
    append('driver',DRIVER)
    f=out/'application.asl';f.write_text(''.join(chunks));trace=out/'application.trace';trace.unlink(missing_ok=True)
    cmds=[]; expected=[]
    def command(src,answer=None):
        cmds.append(src)
        if answer is not None: expected.append(answer)
    for k in range(32):
        word=0x76543210ABC00000 + k
        command(f"_R[{k}] = '{word:064b}';")
        command(f'Read({k})',f"64'{(word if k!=31 else 0):064b}'")
    values=[(0,'Zero',0),(1,'Nonzero',1),(0x000fffffffffffff,'Nonzero',1),(0x0010000000000000,'Nonzero',1),
            (0x3ff0000000000000,'Nonzero',1),(0x7fefffffffffffff,'Nonzero',1),(0x7ff0000000000000,'Infinity',1),
            (0x7ff8000000000001,'QNaN',0),(0x7ff0000000000001,'SNaN',0)]
    for flush in (0,1):
        command(f"InControl.FZ = '{flush}';")
        for sign in (0,1):
            for mag,kind,magnitude in values:
                denorm=bool(flush and 0<mag<2**52); word=mag+sign*2**63
                fp_type='Zero' if denorm else kind
                comparison=0 if denorm else (-magnitude if sign else magnitude)
                command(f"Capture('{word:064b}')",f"(FPType_{fp_type}, 1'{sign}', {comparison}, {int(denorm)})")
    call='\n'.join(cmds+[':quit',''])
    def native(exe,env=None):
        return subprocess.run([exe,f],input=call,text=True,capture_output=True,check=True,cwd=interp,env=env)
    import os
    base=native(interp/'asli'); measured=native(out/'traced.native',{**os.environ,'ASL_RETURN_TRACE':str(trace)})
    if base.stdout!=measured.stdout or base.stderr or measured.stderr: raise ValueError('different native results')
    actual=base.stdout.split('Type :? for help\n')[-1].splitlines()
    if actual!=expected: raise ValueError((actual[:3],expected[:3],actual[32:35],expected[32:35],len(actual),len(expected)))
    count=Counter()
    for s in trace.read_text().splitlines():
        form,file,n=re.match(r'([^\t]+)\tfile "([^"]+)" line (\d+)',s).groups()
        if file==str(f): name,j=locations[int(n)]
        elif file=='prelude.asl': name,j='ASLi prelude',int(n)
        else: raise ValueError(file)
        count[name,j,form]+=1
    return {'source_sha256':{key:hashlib.sha256(originals[key].encode()).hexdigest() for key in names},
            'supplied_PE':'FPCR record with FZ, FZ16, AHP; register array; input-denormal event counter',
            'registers':32,'unpack_observations':36,'return_counts':[dict(source=k,line=l,ast=t,count=n) for (k,l,t),n in sorted(count.items())],
            'observations':actual}

if __name__=='__main__': print(json.dumps(run(*[Path(x).resolve() for x in sys.argv[1:]]),indent=2))

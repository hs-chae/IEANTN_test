#!/usr/bin/env python3
"""Exercise both DUP encodings and a finite-normal cancellation on the physical words."""
import argparse
import hashlib
import json
from pathlib import Path
import resource
import signal
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser()
for name in ["assembler","linker","qemu","nu","fft"]:
    parser.add_argument(name,type=Path)
args=parser.parse_args()

def binary_word(elf,address):
    data=elf.read_bytes()
    phoff,=struct.unpack_from("<Q",data,32)
    ents,num=struct.unpack_from("<HH",data,54)
    for i in range(num):
        typ,flags,off,addr,_,filesz,_,_=struct.unpack_from("<IIQQQQQQ",data,phoff+i*ents)
        if typ==1 and flags&1 and addr<=address<=addr+filesz-4:
            return struct.unpack_from("<I",data,off+address-addr)[0]
    raise ValueError(f"no executable instruction at {address:#x}")

def execute(code,tmp,text):
    src=tmp/(text+".s")
    obj=tmp/(text+".o")
    elf=tmp/text
    src.write_text("\n".join(code)+"\n")
    subprocess.run([args.assembler,"-o",obj,src],check=True)
    subprocess.run([args.linker,"-o",elf,obj],check=True)
    return subprocess.run([args.qemu,elf],stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                          cwd=tmp,preexec_fn=lambda:resource.setrlimit(resource.RLIMIT_CORE,(0,0)))

scalar=binary_word(args.nu,0x400024)
vector=binary_word(args.fft,0x210b34)
assert (scalar,vector)==(0x1e602840,0x4e62d480)
head=[".text",".global _start","_start:"]
code=head+[f"mov x{k}, #{123+k}" for k in range(31)]+["ldr x26, =data"]
x=lambda reg: "xzr" if reg==31 else f"x{reg}"
for d in range(32):
    for n in range(32):
        word=0x4e080c00|(n<<5)|d
        code += [f"movi v{d}.16b,#0xa5",f".inst {word:#x}",f"str q{d},[x26]",
                 f"movi v{d}.16b,#0x5a",f".inst {word^0x100000:#x}",
                 f"str q{d},[x26,#16]",f"str {x(n)},[x26,#32]","add x26,x26,#48"]
code += ["mov x5,#1","movk x5,#0x10,lsl #48","mov x6,#0","movk x6,#0x8010,lsl #48",
         "mov x7,#0","movk x7,#0x3ff0,lsl #48","msr fpcr,xzr","msr fpsr,xzr",
         "fmov d2,x5","fmov d0,x6",f".inst {scalar:#x}","str d0,[x26]",
         "mrs x8,fpsr","str x8,[x26,#8]","fmov d4,x5","fmov d2,x6",
         "ins v4.d[1],x7","ins v2.d[1],x7",f".inst {vector:#x}","str q0,[x26,#16]",
         "mrs x8,fpsr","str x8,[x26,#32]","mov x0,#1","ldr x1,=data","mov x2,#49200",
         "mov x8,#64","svc #0","mov x0,#0","mov x8,#93","svc #0",".data",".balign 16",
         "data: .space 49200"]
with tempfile.TemporaryDirectory() as path:
    tmp=Path(path)
    completed=execute(code,tmp,"aliases")
    assert completed.returncode==0 and len(completed.stdout)==49200, (completed.returncode,completed.stderr)
    buf=completed.stdout
    for i in range(1024):
        lo,hi,alo,ahi,source=struct.unpack_from("<5Q",buf,i*48)
        assert (lo,hi,alo,ahi)==(source,)*4
        n=i%32
        if n!=26:
            assert source==(0 if n==31 else 123+n)
    scalar_result,fs,lower,upper,fv=struct.unpack_from("<5Q",buf,1024*48)
    assert (scalar_result,fs,lower,upper,fv)==(1,0,1,0x4000000000000000,0)
    illegal=[]
    for raw in [0x0e080c00,0x4e000c00]:
        case=execute(head+[f".inst {raw:#x}","mov x0,#0","mov x8,#93","svc #0"],tmp,f"reserved{raw:x}")
        assert case.returncode == -signal.SIGILL,case.returncode
        illegal.append(hex(raw))
print(json.dumps(dict(qemu=subprocess.check_output([args.qemu,"--version"],text=True).splitlines()[0],
    nu_sha256=hashlib.sha256(args.nu.read_bytes()).hexdigest(),fft_sha256=hashlib.sha256(args.fft.read_bytes()).hexdigest(),
    dup_register_pairs=1024,dup_instructions=2048,reserved_sigill=illegal,
    normal_input_bits=["0010000000000001","8010000000000000"],scalar={"pc":"400024","word":f"{scalar:08x}","result":scalar_result,"fpsr":fs},
    vector={"pc":"210b34","word":f"{vector:08x}","low":lower,"high":f"{upper:016x}","fpsr":fv}),indent=2))

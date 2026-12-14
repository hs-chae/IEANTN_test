#!/usr/bin/env python3
"""Patch a temporary copy of the full FFT ELF, execute it, and read its emitted bytes."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

parser=argparse.ArgumentParser()
for name in ["qemu","sysroot","elf"]:
    parser.add_argument(name,type=Path)
args=parser.parse_args()
src=args.elf.read_bytes()
site=0x210b8c
phoff,=struct.unpack_from("<Q",src,32)
ents,num=struct.unpack_from("<HH",src,54)
offsets=[]
for i in range(num):
    typ,flags,off,va,_,size,_,_=struct.unpack_from("<IIQQQQQQ",src,phoff+i*ents)
    if typ==1 and flags&1 and va<=site<=va+size-4:
        offsets.append(off+site-va)
where,=offsets
word,=struct.unpack_from("<I",src,where)
assert word==0x4e080d01
variants={"original":word,"ignored_bit":word^0x100000,"source_xzr":(word&~(31<<5))|(31<<5)}
def digest(b): return hashlib.sha256(b).hexdigest()
result={}
with tempfile.TemporaryDirectory() as t:
    t=Path(t)
    for name,new in variants.items():
        data=bytearray(src)
        struct.pack_into("<I",data,where,new)
        exe=t/name
        exe.write_bytes(data)
        exe.chmod(0o700)
        proc=subprocess.run([args.qemu,"-L",args.sysroot,"-singlestep","-d","cpu,nochain",
                             "-dfilter","0x210b8c..0x210b8f",exe],capture_output=True,check=True)
        trace=proc.stderr
        visits=len(re.findall(rb"(?m)^ PC=0*210b8c\b",trace))
        vals={int(k):v.decode() for k,v in re.findall(rb"(?m)^COEFFICIENT (\d+) [^\n]* ([0-9a-fA-F]{16})$",proc.stdout)}
        assert visits>0 and len(vals)==17
        result[name]={"word":f"{new:08x}","elf_sha256":digest(data),"visits":visits,
                      "stdout_bytes":len(proc.stdout),"stdout_sha256":digest(proc.stdout),
                      "coefficient_words":[vals[k] for k in range(17)]}
a,b,c=(result[k] for k in variants)
assert a["stdout_sha256"]==b["stdout_sha256"] and a["coefficient_words"]==b["coefficient_words"]
changed=[k for k,(x,y) in enumerate(zip(a["coefficient_words"],c["coefficient_words"])) if x!=y]
assert changed
print(json.dumps({"qemu":subprocess.check_output([args.qemu,"--version"],text=True).splitlines()[0],
    "address":hex(site),"file_offset":hex(where),"variants":result,"changed_indices_with_xzr":changed},indent=2))

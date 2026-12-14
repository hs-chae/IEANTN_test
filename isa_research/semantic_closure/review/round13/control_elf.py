#!/usr/bin/env python3
"""Independently join Lean's five image slices to physical ELF executable sections."""
import argparse
import collections
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[4]
FP = ROOT / "isa_research/fp"
pins = json.loads((ROOT / "isa_research/semantic_closure/SCOPE.json").read_text())["artifacts"]
images = {
    "fftw-output.elf": ("FftwImage", "fftw"),
    "fftw-scalar.elf": ("ScalarImage", "scalarProgram"),
    "fftw-strict.elf": ("FFTImage", "fftProgram"),
    "nu-fenv-strict.elf": ("StrictImage", "strictNu"),
    "nu-folded.elf": ("NuImage", "nu"),
}
forms = {
    "compareRegs": (0xffe0fc1f, 0x1e602010),
    "compareZero": (0xfffffc1f, 0x1e602018),
    "select": (0xffe00c00, 0x1e600c00),
}
def sha(b):
    return hashlib.sha256(b).hexdigest()

def sections(data):
    h = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    assert h[0][:6] == b"\x7fELF\x02\x01" and h[2] == 183 and h[11] == 64
    table = [struct.unpack_from("<IIQQQQIIQQ", data, h[6]+64*i) for i in range(h[12])]
    names = table[h[13]]
    strings = data[names[4]:names[4]+names[5]]
    for off,ty,flags,addr,start,size,*_ in table:
        if flags & 4:
            assert ty == 1 and addr%4 == size%4 == 0 and start+size<=len(data)
            name = strings[off:strings.index(0,off)].decode()
            yield name,addr,data[start:start+size]

def image_bytes(name, declaration):
    source=(FP / "FreshFP" / (name+".lean")).read_text()
    val=re.search(r"^def "+declaration+r" : Image := ⟨(0x[0-9a-fA-F]+),\s*#\[([^\]]+)\]",source,re.M)
    assert val
    return int(val[1],16),bytes(int(x.strip(),0) for x in val[2].split(",") if x.strip())

assert set(images)==set(pins)
report={}
for elf,(module,decl) in images.items():
    data=(FP / "inputs" / elf).read_bytes()
    assert sha(data)==pins[elf]
    base,memory=image_bytes(module,decl)
    pieces=list(sections(data))
    matches=[sec for sec,addr,content in pieces if addr<=base and base+len(memory)<=addr+len(content)
             and content[base-addr:base-addr+len(memory)]==memory]
    assert len(matches)==1
    controls=[]
    for name,addr,content in pieces:
        for off in range(0,len(content),4):
            word,=struct.unpack_from("<I",content,off)
            for form,(mask,value) in forms.items():
                # Widen the scan to every FP precision, including the reserved value;
                # for compare-zero also tolerate nonzero register-field cells.
                broad=mask & ~(3<<22)
                if form=="compareZero":
                    broad &= ~(31<<16)
                if word&broad != value&broad:
                    continue
                assert word&mask==value, f"additional non-D or noncanonical {elf} word {word:#x}"
                assert base<=addr+off<base+len(memory)
                controls.append({"section":name,"address":hex(addr+off),"word":f"{word:08x}","form":form})
    report[elf]={"sha256":sha(data),"executable_sections":[[n,hex(a),len(b)//4] for n,a,b in pieces],
        "lean_image":decl,"image_base":hex(base),"image_words":len(memory)//4,"image_sha256":sha(memory),
        "hits":controls}
assert sum(len(v["hits"]) for v in report.values())==15
parser=argparse.ArgumentParser()
parser.add_argument("--qemu",type=Path)
args=parser.parse_args()
if args.qemu:
    target="nu-fenv-strict.elf"
    details=report[target]
    lo=int(details["image_base"],16)
    hi=lo+4*details["image_words"]
    counts=collections.Counter()
    with tempfile.TemporaryDirectory() as tmp, tempfile.TemporaryFile() as out:
        exe=Path(tmp)/target
        exe.write_bytes((FP/"inputs"/target).read_bytes())
        exe.chmod(0o700)
        with subprocess.Popen([args.qemu,"-singlestep","-d","cpu,nochain",exe],
                              stdout=out,stderr=subprocess.PIPE) as child:
            for line in child.stderr:
                if line.startswith(b" PC="):
                    counts[int(line.split()[0][3:],16)]+=1
            assert child.wait()==0
        out.seek(0)
        d0,fpcr,fpsr=struct.unpack("<QQQ",out.read())
    instructions=sum(v for pc,v in counts.items() if lo<=pc<hi)
    assert (instructions,d0,fpcr,fpsr)==(12245,0x3ea54461706c938b,0,16)
    actual={h["address"]:counts[int(h["address"],16)] for h in details["hits"]}
    assert all(actual.values())
    details["qemu"]={"version":subprocess.check_output([args.qemu,"--version"],text=True).splitlines()[0],
        "instructions":instructions,"d0":hex(d0),"fpcr":fpcr,"fpsr":fpsr,"site_visits":actual,
        "totals":{f:sum(actual[h["address"]] for h in details["hits"] if h["form"]==f) for f in forms}}
print(json.dumps(report,indent=2))

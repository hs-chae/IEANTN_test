"""Optional independent emulator comparison at the Linux process entry and first SVC."""
import argparse
from pathlib import Path
import re
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
FP = ROOT.parent/"fp/inputs"

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("qemu",type=Path)
    qemu=p.parse_args().qemu.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        log=Path(tmp)/"exec.log"
        image=Path(tmp)/"issued.elf"
        image.write_bytes((FP/"fftw-scalar.elf").read_bytes())
        image.chmod(0o700)
        proc=subprocess.run([qemu,"-singlestep","-d","exec,nochain","-D",log,
                             image],capture_output=True,check=True)
        pcs=[int(w,16) for w in re.findall(r"\[\w+/(\w+)/",log.read_text())]
        milestones = [0x430000,0x430008,0x400044,0x430018,0x430028]
        watch = ",".join(f"{pc:#x}..{pc:#x}" for pc in milestones)
        reglog=Path(tmp)/"registers.log"
        subprocess.run([qemu,"-singlestep","-d","cpu,fpu,nochain","-dfilter",watch,"-D",
                        reglog,image],capture_output=True,check=True)
        regs={}
        for s in reglog.read_text().split(" PC=")[1:]:
            pc=int(s.split()[0],16)
            assert pc not in regs
            regs[pc]={k:int(v,16) for k,v in
                      re.findall(r"\b(X\d{2}|SP|PSTATE|FPCR|FPSR)=([0-9a-fA-F]+)",s)}
        assert set(regs)==set(milestones)
        entry, access, call, ret, syscall = [regs[pc] for pc in milestones]
        assert all(r["FPCR"]==0 for r in regs.values())
        assert [r["FPSR"] for r in [entry,access,call,ret,syscall]]==[0,16,16,16,16]
        assert access["X00"]==0x404dd91cbfc1a000 and access["SP"]==entry["SP"]
        assert call["X00"]==call["SP"]==entry["SP"]-160
        assert call["X30"]==ret["X30"]==0x430018
        assert (syscall["X08"],syscall["X00"],syscall["X01"],syscall["X02"])==(
            64,1,call["SP"],136)
    assert pcs[0] == 0x430000
    seen=[pcs.index(pc) for pc in [0x430008,0x400044,0x430018,0x430028]]
    assert seen == [5411,5415,10810,10814],seen
    expected=[int(line.split()[-1],16) for line in (FP/"fftw-fixed-native.txt").read_text().splitlines()]
    assert len(proc.stdout)==136 and list(struct.unpack("<17Q",proc.stdout))==expected
    print("Observed first-call return, second-call entry/return, first SVC at steps",*seen)
    print("Observed FPCR=0, FPSR from 0 to 16 after first call and still 16 at write; "
          "syscall arguments and all 136 output bytes matched.")

if __name__=="__main__":
    main()

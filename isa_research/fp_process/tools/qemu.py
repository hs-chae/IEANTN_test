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
    assert pcs[0] == 0x430000
    seen=[pcs.index(pc) for pc in [0x430008,0x400044,0x430018,0x430028]]
    assert seen == [5411,5415,10810,10814],seen
    expected=[int(line.split()[-1],16) for line in (FP/"fftw-fixed-native.txt").read_text().splitlines()]
    assert len(proc.stdout)==136 and list(struct.unpack("<17Q",proc.stdout))==expected
    print("Observed first-call return, second-call entry/return, first SVC at steps",*seen)
    print("Linux write produced all 136 reference bytes.")

if __name__=="__main__":
    main()

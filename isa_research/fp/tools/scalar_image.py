from pathlib import Path
from elf import ELF
from images import arr
import hashlib
path=Path("inputs/fftw-scalar.elf")
assert hashlib.sha256(path.read_bytes()).hexdigest()=="32ac33f10d6eb1017f633b911970224337fe1994146f5134237d8269b8aea9a1"
elf=ELF(path)
def section(name):
    s=elf.sections[elf.names.index(name)]
    return s[3],elf.bytes(s[3],s[5])
pc,code=section(".producer")
base,rodata=section(".constants")
fmt=lambda a:arr(a,lambda b:f"0x{b:02x}",16)
Path("FreshFP/ScalarImage.lean").write_text("import FreshFP.Machine\n\nnamespace FreshFP\n\n"+f"def scalarProgram : Image := ⟨0x{pc:x},"+fmt(code)+f",0x{base:x},"+fmt(rodata)+"⟩\n\nend FreshFP\n")

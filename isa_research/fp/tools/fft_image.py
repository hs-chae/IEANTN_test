from pathlib import Path
from elf import ELF
from images import arr
def extract(path,name,dest):
    elf=ELF(path)
    def section(n):
        s=elf.sections[elf.names.index(n)]
        return s[3],elf.bytes(s[3],s[5])
    pc,code=section('.text');db,data=section('.rodata');gb,got=section('.got')
    fmt=lambda a:arr(a,lambda b:f"0x{b:02x}",16)
    prefix="" if name=="fftProgram" else name
    gotBase=prefix+"GotBase" if prefix else "gotBase"
    gotBytes=prefix+"GotBytes" if prefix else "gotBytes"
    Path(dest).write_text(f"import FreshFP.Machine\n\nnamespace FreshFP\n\ndef {name} : Image := ⟨0x{pc:x},"+fmt(code)+f",0x{db:x},"+fmt(data)+"⟩\n\n"+f"def {gotBase} : UInt64 := 0x{gb:x}\ndef {gotBytes} : Array UInt8 := "+fmt(got)+"\n\nend FreshFP\n")
if __name__=="__main__":
    extract("inputs/fftw-strict.elf","fftProgram","FreshFP/FFTImage.lean")

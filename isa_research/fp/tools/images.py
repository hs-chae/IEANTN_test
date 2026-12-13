from pathlib import Path
from elf import ELF
def arr(xs, fmt, count):
    strings=[fmt(x) for x in xs]
    return "#[\n  "+",\n  ".join(", ".join(strings[i:i+count]) for i in range(0,len(xs),count))+"]"
def emit(filename, sym, ident, expected):
    e=ELF("inputs/"+filename); base,sz=e.symbols[sym]
    data=e.sections[e.names.index(".constants")]
    content="import FreshFP.Machine\n\nnamespace FreshFP\n\n"
    content+=f"def {ident} : Image := ⟨0x{base:x}, "+arr(e.bytes(base,sz),lambda x:f"0x{x:02x}",16)+f", 0x{data[3]:x}, "+arr(e.bytes(data[3],data[5]),lambda x:f"0x{x:02x}",16)+"⟩\n\n"
    content+=f"def {ident}Expected : Array UInt64 := "+arr(expected,lambda x:f"0x{x:016x}",4)+"\n\nend FreshFP\n"
    Path("FreshFP/"+ident.capitalize()+"Image.lean").write_text(content)
if __name__=="__main__":
    import sys
    if "fftw" in sys.argv:
        words=[int(l.split()[-1],16) for l in Path("inputs/fftw-fixed-native.txt").read_text().splitlines()]
        emit("fftw-output.elf","fftw_output","fftw",words)
    if "nu" in sys.argv:
        bits=int(Path("inputs/fks2-native.txt").read_text().splitlines()[0].split("=")[1],16)
        emit("nu-folded.elf","fks2_value","nu",[bits])

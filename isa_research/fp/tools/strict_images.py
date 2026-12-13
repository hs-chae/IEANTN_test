from pathlib import Path
from elf import ELF
from images import arr
import collections
import hashlib
images=[]
inventory=["artifact\tsymbol\taddress\traw_word\tassembly"]
for filename,functions in [('nu-fenv-strict.elf',['fks2_value']),('fftw-strict.elf',['main','n1_8','t2_8','mt_fftw_direct','mt_fftw_twiddle'])]:
    elf=ELF("inputs/"+filename)
    for sym in functions:
        rows=list(elf.disassemble(sym))
        for pc,w,m in rows:
            inventory.append(f"{filename}\t{sym}\t{pc:08x}\t{w:08x}\t{m.replace(chr(9),' ')}")
    if filename.startswith('nu'):
        pc,sz=elf.symbols['fks2_value']; ds=elf.sections[elf.names.index('.constants')]
        images.append(('strictNu',pc,elf.bytes(pc,sz),ds[3],elf.bytes(ds[3],ds[5])))
    else:
        pc=0x210d44
        images.append(('fftPair',pc,elf.bytes(pc,8),0,[]))
Path("audit/strict-inventory.tsv").write_text("\n".join(inventory)+"\n")
out=["import FreshFP.Machine\n\nnamespace FreshFP\n\n"]
for name,pc,raw,data_addr,ds in images:
    out+=[f"def {name} : Image := ⟨0x{pc:x}, "+arr(raw,lambda x:f"0x{x:02x}",16)+f", 0x{data_addr:x}, "+arr(ds,lambda x:f"0x{x:02x}",16)+"⟩\n\n"]
Path("FreshFP/StrictImage.lean").write_text("".join(out)+"end FreshFP\n")

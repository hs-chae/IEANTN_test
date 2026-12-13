"""Read a little-endian ELF64 object and use system LLVM only for diagnostics."""
import ctypes
from pathlib import Path
import struct

class ELF:
    def __init__(self, path):
        self.data = Path(path).read_bytes()
        assert self.data[:6] == b"\x7fELF\x02\x01"
        assert struct.unpack_from("<HH", self.data,16) == (2,183)
        off = struct.unpack_from("<Q", self.data,40)[0]
        size,count,strings = struct.unpack_from("<HHH", self.data,58)
        self.sections=[struct.unpack_from("<IIQQQQIIQQ",self.data,off+i*size) for i in range(count)]
        def string(table,idx):
            return self.data[table+idx:].split(b"\0",1)[0].decode()
        self.names=[string(self.sections[strings][4],s[0]) for s in self.sections]
        self.symbols={}
        for s in self.sections:
            if s[1]!=2: continue
            for i in range(s[4],s[4]+s[5],s[9]):
                n,info,_,_,v,sz=struct.unpack_from("<IBBHQQ",self.data,i)
                if n: self.symbols[string(self.sections[s[6]][4],n)]=(v,sz)
    def bytes(self,addr,size):
        for s in self.sections:
            if s[1]!=8 and s[3]<=addr and addr+size<=s[3]+s[5]:
                a=s[4]+addr-s[3]
                return self.data[a:a+size]
        raise ValueError((addr,size))
    def disassemble(self,symbol):
        lib=ctypes.CDLL("libLLVM-15.so")
        for name in ("LLVMInitializeAArch64TargetInfo","LLVMInitializeAArch64TargetMC","LLVMInitializeAArch64Disassembler"):
            getattr(lib,name)()
        lib.LLVMCreateDisasm.restype=ctypes.c_void_p
        ctx=lib.LLVMCreateDisasm(b"aarch64-linux-gnu",None,0,None,None)
        lib.LLVMDisasmInstruction.argtypes=[ctypes.c_void_p,ctypes.c_char_p,ctypes.c_uint64,ctypes.c_uint64,ctypes.c_char_p,ctypes.c_size_t]
        lib.LLVMDisasmInstruction.restype=ctypes.c_size_t
        addr,size=self.symbols[symbol]
        for pc in range(addr,addr+size,4):
            raw=self.bytes(pc,4)
            buf=ctypes.create_string_buffer(160)
            assert lib.LLVMDisasmInstruction(ctx,raw,4,pc,buf,len(buf))==4
            yield pc,int.from_bytes(raw,"little"),buf.value.decode().strip()
if __name__=="__main__":
    import sys
    elf=ELF(sys.argv[1])
    for fn in sys.argv[2:]:
        for pc,w,ins in elf.disassemble(fn): print(f"{pc:08x} {w:08x} {ins}")

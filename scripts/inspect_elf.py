"""Inspect the supplied ELF using the system LLVM disassembler."""
import ctypes
from pathlib import Path
import struct

llvm = ctypes.CDLL("libLLVM-15.so")
for name in ("LLVMInitializeAArch64TargetInfo", "LLVMInitializeAArch64TargetMC",
             "LLVMInitializeAArch64Disassembler"):
    getattr(llvm, name)()
llvm.LLVMCreateDisasm.restype = ctypes.c_void_p
ctx = llvm.LLVMCreateDisasm(b"aarch64-linux-gnu", None, 0, None, None)
llvm.LLVMDisasmInstruction.argtypes = [ctypes.c_void_p, ctypes.c_char_p,
    ctypes.c_uint64, ctypes.c_uint64, ctypes.c_char_p, ctypes.c_size_t]
llvm.LLVMDisasmInstruction.restype = ctypes.c_size_t
elf = Path("input/primecover.elf").read_bytes()
table = struct.unpack_from("<Q", elf, 40)[0]
size, count, strings = struct.unpack_from("<HHH", elf, 58)
def section(i):
    return struct.unpack_from("<IIQQQQIIQQ", elf, table + i * size)
strtab = section(strings)[4]
for i in range(count):
    name, _, _, pc, pos, length, *_ = section(i)
    if elf[strtab + name:].split(b"\0", 1)[0] == b".producer":
        assert (pc, length) == (0x400000, 164)
        for off in range(0, length, 4):
            raw = elf[pos+off:pos+off+4]
            buf = ctypes.create_string_buffer(120)
            assert llvm.LLVMDisasmInstruction(ctx, raw, len(raw), pc+off, buf, len(buf)) == 4
            print(f"{off//4:2} {pc+off:08x} {int.from_bytes(raw,'little'):08x} {buf.value.decode().strip()}")

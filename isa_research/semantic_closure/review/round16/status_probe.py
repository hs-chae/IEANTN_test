#!/usr/bin/env python3
"""Replay signed endpoints and both sticky-flag orders with the actual ELF FADD words."""
import argparse
import hashlib
import json
import struct
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser()
for name in ("assembler", "linker", "qemu", "nu", "fft"):
    parser.add_argument(name, type=Path)
args = parser.parse_args()


def instruction(elf, pc):
    data = elf.read_bytes()
    phoff, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        typ, flags, off, va, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, phoff + stride*i)
        if typ == 1 and flags & 1 and va <= pc <= va + size - 4:
            return struct.unpack_from("<I", data, off + pc - va)[0]
    raise ValueError(f"no instruction at {pc:#x}")


scalar = instruction(args.nu, 0x400024)
vector = instruction(args.fft, 0x210b34)
assert (scalar, vector) == (0x1e602840, 0x4e62d480)
normal = 1 << 52
sign = 1 << 63
one = 0x3ff0000000000000
half_ulp = 0x3ca0000000000000
code = [".text", ".global _start", "_start:", "msr fpcr,xzr", "ldr x25,=results"]
inputs = []
expected = []
for q in (1, normal-1):
    for negative in (False, True):
        x = (normal + q) | (sign if negative else 0)
        y = normal | (0 if negative else sign)
        tiny = q | (sign if negative else 0)
        for initial in (0, 0x89, 0x9f):
            for tiny_high in (False, True):
                a, b, c, d = (one, half_ulp, x, y) if tiny_high else (x, y, one, half_ulp)
                index = len(inputs)
                inputs.append((x, y, a, b, c, d))
                code.extend([f"ldr x24,=case{index}", f"mov x23,#{initial}", "msr fpsr,x23",
                             "ldp d2,d0,[x24]", f".inst {scalar:#x}", "str d0,[x25]",
                             "mrs x22,fpsr", "str x22,[x25,#8]", "msr fpsr,x23",
                             "ldr d4,[x24,#16]", "ldr d2,[x24,#24]", "ldr x21,[x24,#32]",
                             "ins v4.d[1],x21", "ldr x20,[x24,#40]", "ins v2.d[1],x20",
                             f".inst {vector:#x}", "str q0,[x25,#16]", "mrs x22,fpsr",
                             "str x22,[x25,#32]", "add x25,x25,#40"])
                lo, hi = (one, tiny) if tiny_high else (tiny, one)
                expected.append((tiny, initial, lo, hi, initial | 16))
size = len(inputs)*40
midpoint_cases = [
    (0x7fefffffffffffff, 0x7c80000000000000, 0x7fefffffffffffff, 0x10),
    (0x7fefffffffffffff, 0x7c90000000000000, 0x7ff0000000000000, 0x14),
    (0xffefffffffffffff, 0xfc90000000000000, 0xfff0000000000000, 0x14),
]
for i in range(len(midpoint_cases)):
    code.extend([f"ldr x24,=bound{i}", "msr fpsr,xzr", "ldp d2,d0,[x24]", f".inst {scalar:#x}",
                 "str d0,[x25]", "mrs x22,fpsr", "str x22,[x25,#8]", "add x25,x25,#16"])
total_size = size + 16*len(midpoint_cases)
code.extend(["mov x0,#1", "ldr x1,=results", f"mov x2,#{total_size}", "mov x8,#64", "svc #0",
             "mov x0,#0", "mov x8,#93", "svc #0", ".data", ".balign 16", f"results: .space {total_size}"])
for index, words in enumerate(inputs):
    code.append(f"case{index}: .quad " + ",".join(hex(x) for x in words))
for index, (x, y, _, _) in enumerate(midpoint_cases):
    code.append(f"bound{index}: .quad {x:#x},{y:#x}")
with tempfile.TemporaryDirectory() as temporary:
    path = Path(temporary)
    asm, obj, elf = (path / name for name in ("probe.s", "probe.o", "probe"))
    asm.write_text("\n".join(code) + "\n")
    subprocess.run([args.assembler, "-o", obj, asm], check=True)
    subprocess.run([args.linker, "-o", elf, obj], check=True)
    output = subprocess.check_output([args.qemu, elf])
assert list(struct.iter_unpack("<5Q", output[:size])) == expected
assert list(struct.iter_unpack("<2Q", output[size:])) == [(w, status) for _, _, w, status in midpoint_cases]
print(json.dumps({
    "qemu": subprocess.check_output([args.qemu, "--version"], text=True).splitlines()[0],
    "nu_sha256": hashlib.sha256(args.nu.read_bytes()).hexdigest(),
    "fft_sha256": hashlib.sha256(args.fft.read_bytes()).hexdigest(),
    "scalar_word": hex(scalar), "vector_word": hex(vector), "scalar_cases": len(inputs),
    "vector_cases": len(inputs), "fractions": [1, normal-1], "negative": [False, True],
    "initial_status": ["0x0", "0x89", "0x9f"], "vector_tiny_lane": ["lower", "upper"],
    "other_lane": ["1.0", "2^-53"], "returned_bytes": size,
    "returned_sha256": hashlib.sha256(output[:size]).hexdigest(),
    "overflow_boundary": [
        {"x": f"{x:016x}", "y": f"{y:016x}", "returned": f"{w:016x}", "fpsr": hex(status)}
        for x, y, w, status in midpoint_cases
    ],
    "overflow_boundary_bytes_sha256": hashlib.sha256(output[size:]).hexdigest()
}, indent=2))

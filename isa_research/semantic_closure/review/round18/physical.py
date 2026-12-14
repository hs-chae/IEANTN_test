#!/usr/bin/env python3
"""Independent integer-grid FADD reimplementation and physical A64 QEMU comparison."""
import argparse
import hashlib
import json
import random
import struct
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser()
for name in ("assembler", "linker", "qemu", "nu", "fft"):
    parser.add_argument(name, type=Path)
args = parser.parse_args()
sign = 1 << 63
frac_mask = (1 << 52) - 1
quiet = 1 << 51
inf = 0x7ff0000000000000


def fetch(path, pc):
    data = path.read_bytes()
    offset, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        typ, flags, pos, address, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, offset + i*stride)
        if typ == 1 and flags & 1 and address <= pc <= address + size - 4:
            return struct.unpack_from("<I", data, pos + pc - address)[0]
    raise ValueError(hex(pc))


def classify(w):
    mag = w & ~sign
    if mag < inf:
        return "finite"
    if mag == inf:
        return "infinite"
    return "quiet" if w & quiet else "signaling"


def units(w):
    exponent = (w >> 52) & 2047
    magnitude = (w & frac_mask) if exponent == 0 else ((1 << 52) | (w & frac_mask)) << (exponent - 1)
    return -magnitude if w & sign else magnitude


def add(x, y, fpsr):
    cx, cy = classify(x), classify(y)
    for cls in ("signaling", "quiet"):
        for c, w in ((cx, x), (cy, y)):
            if cls == c:
                return w | quiet, fpsr | int(cls == "signaling")
    if cx == cy == "infinite" and x != y:
        return inf | quiet, fpsr | 1
    if cx == "infinite" or cy == "infinite":
        return x if cx == "infinite" else y, fpsr
    v = units(x) + units(y)
    if v == 0:
        return sign if x == y == sign else 0, fpsr
    magnitude = abs(v)
    shift = max(magnitude.bit_length() - 53, 0)
    scale = 1 << shift
    sig, remainder = divmod(magnitude, scale)
    if 2*remainder > scale or 2*remainder == scale and sig % 2:
        sig += 1
    if sig == 1 << 53:
        sig >>= 1
        shift += 1
    biased = shift + 1 if sig >= 1 << 52 else 0
    sg = sign if v < 0 else 0
    if biased >= 2047:
        return sg | inf, fpsr | 20
    return sg | (biased << 52) | (sig & frac_mask), fpsr | (16 if remainder else 0)


raw_s = fetch(args.nu, 0x400024)
raw_v = fetch(args.fft, 0x210b34)
assert (raw_s, raw_v) == (0x1e602840, 0x4e62d480)
positive = [0, 1, 2, quiet, frac_mask, 1 << 52, (1 << 52)+1, 0x3ca0000000000000,
            0x3ff0000000000000, 0x7c90000000000000, inf-1, inf, inf+1,
            inf+12345, inf+quiet, inf+quiet+27]
corpus = [w | s for s in (0, sign) for w in positive]
pairs = [(x, y) for x in corpus for y in corpus]
rng = random.Random(20261213)
pairs.extend((rng.getrandbits(64), rng.getrandbits(64)) for _ in range(128))
records, expected = bytearray(), bytearray()
for i, (x, y) in enumerate(pairs):
    a, b = pairs[(i*157 + 31) % len(pairs)]
    for state in (0, 8, 128, 159):
        records.extend(struct.pack("<5Q", x, y, a, b, state))
        w, t = add(x, y, state)
        hi, end = add(a, b, t)
        expected.extend(struct.pack("<5Q", w, t, w, hi, end))
count = len(records)//40
physical = f"""
.text
.global _start
_start:
    msr fpcr,xzr
    ldr x24,=input_data
    ldr x25,=results
    ldr x26,={count}
loop:
    ldr x23,[x24,#32]
    msr fpsr,x23
    ldp d2,d0,[x24]
    .inst {raw_s:#x}
    str d0,[x25]
    mrs x22,fpsr
    str x22,[x25,#8]
    msr fpsr,x23
    ldp d4,d2,[x24]
    ldp x20,x21,[x24,#16]
    ins v4.d[1],x20
    ins v2.d[1],x21
    .inst {raw_v:#x}
    str q0,[x25,#16]
    mrs x22,fpsr
    str x22,[x25,#32]
    add x24,x24,#40
    add x25,x25,#40
    subs x26,x26,#1
    b.ne loop
    mov x0,#1
    ldr x1,=results
    ldr x2,={len(expected)}
    mov x8,#64
    svc #0
    mov x0,#0
    mov x8,#93
    svc #0
.data
.balign 16
input_data: .incbin "inputs.bin"
.bss
.balign 16
results: .space {len(expected)}
"""
with tempfile.TemporaryDirectory() as temporary:
    p = Path(temporary)
    (p/"inputs.bin").write_bytes(records)
    (p/"program.s").write_text(physical)
    subprocess.run([args.assembler, "-o", "program.o", "program.s"], cwd=p, check=True)
    subprocess.run([args.linker, "-o", "program", "program.o"], cwd=p, check=True)
    observed = subprocess.check_output([args.qemu,p/"program"])
if observed != expected:
    for i, (a, b) in enumerate(zip(struct.iter_unpack("<5Q", observed), struct.iter_unpack("<5Q", expected))):
        if a != b:
            raise AssertionError((i, struct.unpack_from("<5Q", records, i*40), a, b))
    raise AssertionError("length mismatch")
print(json.dumps({
    "emulator": subprocess.check_output([args.qemu, "--version"], text=True).splitlines()[0],
    "source_elf_sha256": [hashlib.sha256(p.read_bytes()).hexdigest() for p in (args.nu, args.fft)],
    "physical_words": [f"{w:08x}" for w in (raw_s, raw_v)], "boundary_operands": len(corpus),
    "exhaustive_ordered_boundary_pairs": len(corpus)**2, "seeded_additional_pairs": 128, "seed": 20261213,
    "initial_fpsr": [0,8,128,159], "scalar_cases": count, "vector_cases": count,
    "input_sha256": hashlib.sha256(records).hexdigest(), "returned_bytes": len(observed),
    "returned_sha256": hashlib.sha256(observed).hexdigest()
}, indent=2))

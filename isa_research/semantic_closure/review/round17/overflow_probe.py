#!/usr/bin/env python3
"""Apply the physical scalar and vector FADD encodings to signed overflow boundary pairs."""
import argparse
import hashlib
import itertools
import json
import struct
import subprocess
import tempfile
from pathlib import Path

parser = argparse.ArgumentParser()
for name in ("assembler", "linker", "qemu", "nu", "fft"):
    parser.add_argument(name, type=Path)
args = parser.parse_args()


def fetch(elf, pc):
    data = elf.read_bytes()
    table, = struct.unpack_from("<Q", data, 32)
    stride, count = struct.unpack_from("<HH", data, 54)
    for i in range(count):
        typ, bits, off, va, _, size, _, _ = struct.unpack_from("<IIQQQQQQ", data, table + stride*i)
        if typ == 1 and bits & 1 and va <= pc <= va + size - 4:
            return struct.unpack_from("<I", data, off + pc - va)[0]
    raise ValueError(f"no instruction at {pc:#x}")


high = 0x7fefffffffffffff
inf = 0x7ff0000000000000
half = 0x7c90000000000000
power = 0x7fe0000000000000
sign = 1 << 63
one = 0x3ff0000000000000
fixtures = [
    ("positive_overflow_tie", high, half, inf, 20),
    ("negative_overflow_tie", high | sign, half | sign, inf | sign, 20),
    ("positive_power_zero_initial_error", power, power, inf, 20),
    ("negative_power_zero_initial_error", power | sign, power | sign, inf | sign, 20),
    ("below_overflow_midpoint", high, 0x7c80000000000000, high, 16),
    ("tiny_exact", 0x0010000000000001, 0x8010000000000000, 1, 0),
    ("normal_halfway", one, 0x3ca0000000000000, one, 16),
]
initial = [0, 4, 16, 0x89, 0x9f]
scalar, vector = fetch(args.nu, 0x400024), fetch(args.fft, 0x210b34)
assert (scalar, vector) == (0x1e602840, 0x4e62d480)
assembly = [".text", ".global _start", "_start:", "msr fpcr,xzr", "ldr x25,=results"]
data = []
expected = []
for i, (lo, hi, status) in enumerate(itertools.product(fixtures, fixtures, initial)):
    assembly.extend([f"ldr x24,=case{i}", f"mov x23,#{status}", "msr fpsr,x23", "ldp d2,d0,[x24]",
                     f".inst {scalar:#x}", "str d0,[x25]", "mrs x22,fpsr", "str x22,[x25,#8]",
                     "msr fpsr,x23", "ldp d4,d2,[x24]", "ldp x20,x21,[x24,#16]",
                     "ins v4.d[1],x20", "ins v2.d[1],x21", f".inst {vector:#x}",
                     "str q0,[x25,#16]", "mrs x22,fpsr", "str x22,[x25,#32]", "add x25,x25,#40"])
    data.append(f"case{i}: .quad {lo[1]:#x},{lo[2]:#x},{hi[1]:#x},{hi[2]:#x}")
    expected.append((lo[3], status | lo[4], lo[3], hi[3], status | lo[4] | hi[4]))
size = 40*len(data)
assembly.extend(["mov x0,#1", "ldr x1,=results", f"mov x2,#{size}", "mov x8,#64", "svc #0",
                 "mov x0,#0", "mov x8,#93", "svc #0", ".data", ".balign 16", f"results: .space {size}", *data])
with tempfile.TemporaryDirectory() as temporary:
    path = Path(temporary)
    src, obj, exe = (path / item for item in ("overflow.s", "overflow.o", "overflow"))
    src.write_text("\n".join(assembly) + "\n")
    subprocess.run([args.assembler, "-o", obj, src], check=True)
    subprocess.run([args.linker, "-o", exe, obj], check=True)
    returned = subprocess.check_output([args.qemu, exe])
assert list(struct.iter_unpack("<5Q", returned)) == expected
print(json.dumps({
    "qemu": subprocess.check_output([args.qemu, "--version"], text=True).splitlines()[0],
    "source_elf_sha256": [hashlib.sha256(p.read_bytes()).hexdigest() for p in (args.nu, args.fft)],
    "raw": [f"{x:08x}" for x in (scalar, vector)],
    "fixture_names": [f[0] for f in fixtures],
    "initial_fpsr": initial, "scalar_visits": len(data), "vector_visits": len(data),
    "distinct_scalar_inputs_and_statuses": len(fixtures)*len(initial),
    "ordered_vector_inputs_and_statuses": len(data), "returned_bytes": len(returned),
    "returned_sha256": hashlib.sha256(returned).hexdigest()
}, indent=2))

"""Extract the loadable PrimeCover segment and validate its cross-project contract."""

import hashlib
import json
from pathlib import Path
import struct


def digest(data):
    return hashlib.sha256(data).hexdigest()


def make(elf, manifest):
    data = elf.read_bytes()
    if data[:6] != b"\x7fELF\x02\x01" or struct.unpack_from("<H", data, 18)[0] != 183:
        raise ValueError("require a 64-bit little-endian AArch64 ELF")
    ph = struct.unpack_from("<Q", data, 32)[0]
    stride, count = struct.unpack_from("<HH", data, 54)
    load = []
    for i in range(count):
        ty, flags, off, va, _, fsz, msz, align = struct.unpack_from(
            "<IIQQQQQQ", data, ph + i * stride
        )
        if ty == 1:
            load.append(
                dict(
                    va=va,
                    file_offset=off,
                    file_size=fsz,
                    memory_size=msz,
                    flags=flags,
                    alignment=align,
                )
            )
    [routine] = [p for p in load if p["va"] == 0x400000 and p["flags"] == 5]
    off = routine["file_offset"]
    code = data[off : off + routine["file_size"]]
    words = struct.unpack("<41I", code)
    lock = json.loads(manifest.read_text())
    if (
        digest(code) != lock["routine"]["sha256"]
        or digest(data) != lock["files"]["primecover.elf"]["sha256"]
    ):
        raise ValueError("unrecognized ELF or routine")
    return dict(
        schema=1,
        instance="PC-3273-D125",
        base="40ac57fc49be01080601e08ab52355cab5d25956",
        artifact={
            "name": "B_existing",
            "elf_sha256": digest(data),
            "bytes": len(data),
            "segments": load,
            "routine_sha256": digest(code),
            "routine_bytes": len(code),
            "instructions": len(words),
            "unique_words": len(set(words)),
            "word_order": "little endian",
            "source_sha256": lock["files"]["primecover.c"]["sha256"],
            "compiler_handshake": "Same ELF digest for the recovered-C build in compiler_validation/isa-contract-v1.json. Compiler-proof ownership stays on binary-compiler.",
        },
        revisions={
            "arm64_semantics": "72cffaefbd014bdc9dea1765251eb851cf02914a",
            "s2n_bignum": "aa59eba476b9f08fd1f09b6db5ede656f2f48eb0",
            "hol_light": "a4e3638841f84c246c7fd58f092f1f2734a0514d",
            "lean_port": "488ec1ea1beb3a9a40bd7156f6058e09888fc39c",
        },
        arm={
            "release": "DDI 2019-12 v8.6-A A64 XML (legacy ASL0)",
            "sha256": "723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65",
            "selected_platform": "Armv8.0-A AArch64 EL0 under EL1, 48-bit PA, one PE, stable flat mapping, normal little-endian memory, no asynchronous events",
        },
        abi={
            "pc": 4194304,
            "stop_on_first_pc": 4259872,
            "x30": 4259872,
            "x0_x4": [3273, 89693, 125, 512, 0x420008],
            "code": "41 executable loaded words",
            "output": "512 aligned, readable/writable 8-byte slots at 0x420008",
            "arbitrary": "initial scratch, flags, output contents and unrelated memory",
            "post": "return count 454, ordered little-endian buffer, first return, SP/callee saves and memory outside written bytes",
            "observables": [
                "raw decode",
                "PC",
                "GPR",
                "SP",
                "NZCV",
                "SIMD",
                "byte data",
                "permissions/faults",
                "FPSR",
                "events when present",
            ],
        },
        math={
            "cover_real": [3273, 89693],
            "strict_prime_factor_denominator": 125,
            "assumption": "Dusart2018.v1.proposition_5_4",
            "n_minimum": 10712529,
            "gain": "1+1/(10*n) over the reals",
        },
    )


if __name__ == "__main__":
    d = Path(__file__).resolve().parents[2] / "binary_lcm/image"
    print(json.dumps(make(d / "primecover.elf", d / "MANIFEST.json"), indent=2))

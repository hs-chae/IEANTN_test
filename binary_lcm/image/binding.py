#!/usr/bin/env python3
"""Bind the selected ELF's loaded bytes to the Lean source of the proof."""
import argparse
from pathlib import Path
import struct
import sys

HERE = Path(__file__).resolve().parent
MODULE = HERE / "PrimeCoverImage.lean"
ELF = HERE / "primecover.elf"
BASE, HARNESS, RECORD = 0x400000, 0x410000, 0x420000
SIZE = 164


def require(condition, description):
    if not condition:
        raise ValueError(description)


def loaded_image(data):
    ident, kind, machine, version, entry, phoff, shoff, flags, ehsize, phsize, nprog, shsize, nsect, names_index = struct.unpack_from("<16sHHIQQQIHHHHHH", data)
    require(ident[:9] == b"\x7fELF\x02\x01\x01\x00\x00", "expected little-endian ELF64")
    require((kind, machine, version, entry, flags, ehsize, phsize, nprog, shsize) ==
            (2, 183, 1, HARNESS, 0, 64, 56, 3, 64), "unexpected ELF executable layout")
    segments = [struct.unpack_from("<II6Q", data, phoff + i * phsize) for i in range(nprog)]
    expected = [(5, BASE, SIZE, SIZE), (5, HARNESS, 80, 80), (6, RECORD, 0, 4104)]
    for (typ, perms, offset, vaddr, paddr, filesz, memsz, align), shape in zip(segments, expected):
        require(typ == 1 and (perms, vaddr, filesz, memsz) == shape, "unexpected PT_LOAD mapping")
        require(paddr == vaddr and align == 4096 and offset % align == vaddr % align, "segment alignment")
        require(offset + filesz <= len(data), "truncated segment")
    sections = [struct.unpack_from("<IIQQQQIIQQ", data, shoff + i * shsize) for i in range(nsect)]
    names = sections[names_index]
    strings = data[names[4]:names[4]+names[5]]
    for name_index, typ, sflags, address, offset, size, *_ in sections:
        name = strings[name_index:strings.index(b"\0", name_index)]
        require(typ not in (4, 9, 6, 19), "unexpected relocation/dynamic section")
        if sflags & 2:
            require(name in (b".producer", b".harness", b".output"), "unexpected loaded section")
    offset = segments[0][2]
    return offset, data[offset:offset + SIZE]


def literals(items, width, per_line):
    formatted = [f"0x{v:0{width}x}" for v in items]
    return "[\n" + ",\n".join("  " + ", ".join(formatted[i:i + per_line])
                                 for i in range(0, len(items), per_line)) + "\n]"


def lean_source(image):
    words = [w for (w,) in struct.iter_unpack("<I", image)]
    return f"""-- Copyright (c) 2026 IEANTN contributors. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
-- Authors: IEANTN contributors
-- Generated from the loaded routine segment by image/binding.py.
namespace BinaryLCM.Image

def entry : Nat := 0x400000
def returnAddress : Nat := 0x410020
def outputBase : Nat := 0x420008

def bytes : List Nat := {literals(image, 2, 12)}

def words : List Nat := {literals(words, 8, 4)}

def wordBytes (w : Nat) : List Nat :=
  [w % 256, w / 256 % 256, w / 65536 % 256, w / 16777216 % 256]

set_option maxRecDepth 5000
theorem words_encode_bytes : words.flatMap wordBytes = bytes := rfl
theorem size_bytes : bytes.length = 164 := rfl

end BinaryLCM.Image
"""


def check(data):
    offset, code = loaded_image(data)
    if lean_source(code) != MODULE.read_text():
        raise ValueError("PT_LOAD routine differs from canonical Lean image")
    return offset


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf", type=Path, nargs="?", default=ELF)
    parser.add_argument("--emit", action="store_true", help="write a new Lean image for review")
    parser.add_argument("--mutation-test", action="store_true")
    args = parser.parse_args()
    data = args.elf.read_bytes()
    if args.emit:
        MODULE.write_text(lean_source(loaded_image(data)[1]))
    offset = check(data)
    if args.mutation_test:
        # Change the divisor-tested candidate decrement immediate from 1 to 0.
        damaged = bytearray(data)
        damaged[offset + 0x75] ^= 4
        try:
            check(damaged)
        except ValueError as exc:
            require("differs from canonical Lean image" in str(exc), str(exc))
        else:
            raise ValueError("mutated instruction passed")
        print("Changed SUB immediate at routine offset 0x74 was rejected.")
    print(f"Matched all {SIZE} bytes of the loaded pc_cover routine at 0x{BASE:x}.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, IndexError, struct.error) as err:
        sys.exit(str(err))

"""Extract the 41 native gate inputs from the executable PT_LOAD segment."""
import hashlib
import struct
from pathlib import Path

here = Path(__file__).resolve().parent
elf = (here.parents[1] / "binary_lcm/image/primecover.elf").read_bytes()
assert elf[:6] == b"\x7fELF\x02\x01"
assert struct.unpack_from("<H", elf, 18)[0] == 183
phoff, = struct.unpack_from("<Q", elf, 32)
size, count = struct.unpack_from("<HH", elf, 54)
segments = [struct.unpack_from("<IIQQQQQQ", elf, phoff + i*size) for i in range(count)]
[(kind, flags, ofs, pc, _, n, _, _)] = [p for p in segments if p[0] == 1 and p[3] == 0x400000]
assert flags == 5 and n == 164
code = elf[ofs:ofs+n]
with (here/"sites.tsv").open("w") as out:
    out.write("word\tsite\tpc\n")
    for i,(w,) in enumerate(struct.iter_unpack("<I",code)):
        out.write(f"{w:08x}\t{i}\t{pc+4*i:08x}\n")
print(hashlib.sha256(elf).hexdigest(), hashlib.sha256(code).hexdigest())

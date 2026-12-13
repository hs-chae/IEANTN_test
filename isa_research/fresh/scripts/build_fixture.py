"""Extract producer words and derive the numerical candidate for checked replay."""
from math import isqrt
from pathlib import Path
import struct

elf = Path("input/primecover.elf").read_bytes()
sec_table = struct.unpack_from("<Q", elf, 40)[0]
sec_size, sec_count, str_idx = struct.unpack_from("<HHH", elf, 58)
def section(i):
    return struct.unpack_from("<IIQQQQIIQQ", elf, sec_table + sec_size*i)
strtab = section(str_idx)[4]
words = None
for i in range(sec_count):
    name, _, _, address, pos, length, *_ = section(i)
    if elf[strtab+name:].split(b"\0", 1)[0] == b".producer":
        assert (address, length) == (0x400000, 164) and words is None
        words = struct.unpack_from("<41I", elf, pos)
assert words is not None
def chunks(values, width):
    return ",\n  ".join(", ".join(values[i:i+width]) for i in range(0,len(values),width))
def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))
values = []
low = 3273
while low < 89693 and len(values)<512:
    top = (126*low-1)//125
    candidate = next(n for n in range(top, low,-1) if is_prime(n))
    values.append(candidate)
    low = candidate
path = Path("ISAIndependent/Application/Fixture.lean")
path.write_text("""import Std

namespace FreshA64.Application

/-- Little-endian instructions from the ELF's .producer section. -/
def words : Array UInt32 := #[
  """ + chunks([f"0x{w:08x}" for w in words],5) + """]

/-- Numerical candidate computed by descending trial division. The replay checks every store. -/
def expected : List Nat := [
  """ + chunks([str(n) for n in values],12) + """]

end FreshA64.Application
""")
print(f"{len(values)} words of output, from {values[0]} to {values[-1]}")

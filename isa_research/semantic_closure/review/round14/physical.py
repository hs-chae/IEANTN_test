#!/usr/bin/env python3
"""Stream every UDIV operand and compare its order against the returned buffer."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("qemu", type=Path)
parser.add_argument("elf", type=Path)
args = parser.parse_args()
bound, test, guard = 0x40003C, 0x400054, 0x400064
sites = {bound, test, guard}
register = re.compile(rb"X(02|11|12)=([0-9a-fA-F]+)")
events = []
instructions = 0
pc = None
with tempfile.TemporaryFile() as stdout:
    cmd = [str(args.qemu), "-singlestep", "-d", "cpu,nochain", str(args.elf)]
    with subprocess.Popen(cmd, stdout=stdout, stderr=subprocess.PIPE) as proc:
        for line in proc.stderr:
            if line.startswith(b" PC="):
                pc = int(line.split()[0][3:], 16)
                if 0x400000 <= pc <= 0x4000A0:
                    instructions += 1
                regs = {}
            if pc in sites:
                regs.update((int(k), int(v, 16)) for k, v in register.findall(line))
                rhs = 2 if pc == bound else 12
                if 11 in regs and rhs in regs:
                    events.append((pc, regs[11], regs[rhs]))
                    pc = None
        assert proc.wait() == 0
    stdout.seek(0)
    data = stdout.read()
count, = struct.unpack_from("<Q", data)
values = struct.unpack(f"<{count}Q", data[8:])
assert count == 454
expected = []
for lo, result in zip((3273,) + values, values):
    top = lo*126 - 1
    expected.append((bound, top, 125))
    for n in range(top//125, result-1, -1):
        d = 2
        while True:
            expected.append((test, n, d))
            if n % d == 0:
                assert n != result
                break
            d += 1
            expected.append((guard, n, d))
            if d > n//d:
                assert n == result
                break
assert events == expected
def repeats(stream):
    return sum(a[0] == guard and b[0] == test and a[1:] == b[1:]
               for a, b in zip(stream, stream[1:]))
def sequence_hash(stream):
    return sha256(b"".join(struct.pack("<QQQ", *e) for e in stream)).hexdigest()
assert events[:4] == [(bound,412397,125),(test,3299,2),(guard,3299,3),(test,3299,3)]
mutant = events.copy()
mutant[2] = (guard,3299,4)
assert [x[0] for x in mutant] == [x[0] for x in events]
assert [x for x in mutant if x[0]==test] == [x for x in events if x[0]==test]
packed = [e for e in events if e[0] != guard or e[2] > e[1] // e[2]]
restored = []
for item in packed:
    site, n, d = item
    if site == test and d != 2:
        restored.append((guard, n, d))
    restored.append(item)
assert restored == events and len(packed) == 92340
assert [n for site,n,d in packed if site == guard] == list(values)
saved = set(values)
by_site = Counter(x[0] for x in events)
accepted = sum(site == test and n in saved for site,n,d in events)
rejected = by_site[test] - accepted
assert (instructions,len(events),*map(by_site.get,(bound,test,guard)),accepted,rejected,
        repeats(events),repeats(mutant)) == (656214,179993,454,91432,88107,64190,27242,87653,87652)
print(json.dumps(dict(elf_sha256=sha256(args.elf.read_bytes()).hexdigest(),
    qemu_version=subprocess.check_output([args.qemu,"--version"],text=True).splitlines()[0],
    returned_bytes_sha256=sha256(data).hexdigest(), returned_words=count,
    instructions=instructions, events=len(events), by_pc={hex(k):by_site[k] for k in sorted(sites)},
    returned_candidate_tests=accepted, rejected_candidate_tests=rejected,
    adjacent_equal_guard_test_pairs=repeats(events), mutant_pairs=repeats(mutant),
    tuple_encoding="little-endian uint64 (pc,numerator,denominator)",
    returned_words_recovered_from_guards=count, packed_events=len(packed), packed_stream_sha256=sequence_hash(packed),
    ordered_stream_sha256=sequence_hash(events), mutant_stream_sha256=sequence_hash(mutant)),indent=2))

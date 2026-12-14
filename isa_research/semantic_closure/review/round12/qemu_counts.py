#!/usr/bin/env python3
"""Trace the pinned ELF and cross-check the finite operand families on its Linux harness."""
import argparse
import collections
import hashlib
import json
import math
from pathlib import Path
import re
import struct
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("qemu", type=Path)
parser.add_argument("elf", type=Path)
args = parser.parse_args()
sites = {0x40003C, 0x400054, 0x400064}
counts = collections.Counter()
tested = set()
wanted = False
register = re.compile(rb"X(11|12)=([0-9a-fA-F]+)")
with tempfile.TemporaryFile() as output:
    cmd = [str(args.qemu), "-singlestep", "-d", "cpu,nochain", str(args.elf)]
    with subprocess.Popen(cmd, stdout=output, stderr=subprocess.PIPE) as process:
        assert process.stderr is not None
        for line in process.stderr:
            if line.startswith(b" PC="):
                pc = int(line.split()[0][3:], 16)
                counts[pc] += 1
                wanted = pc == 0x400054
                registers = {}
            if wanted:
                registers.update((int(k), int(v, 16)) for k, v in register.findall(line))
                if len(registers) == 2:
                    tested.add((registers[11], registers[12]))
                    wanted = False
        if process.wait() != 0:
            raise RuntimeError("emulator exited unsuccessfully")
    output.seek(0)
    data = output.read()
    count, = struct.unpack_from("<Q", data)
    words = struct.unpack_from(f"<{count}Q", data, 8)
assert len(data) == 8*(count+1) and count == 454
family = {(q,d) for q in words for d in range(2,math.isqrt(q)+1)}
assert len(family) == 64190 and family <= tested
assert len(tested) == counts[0x400054]
assert counts[0x400088] == count
print(json.dumps({
    "elf_sha256": hashlib.sha256(args.elf.read_bytes()).hexdigest(),
    "qemu_version": subprocess.check_output([args.qemu,"--version"],text=True).splitlines()[0],
    "returned_data_sha256": hashlib.sha256(data).hexdigest(),
    "routine_instruction_count": sum(v for k,v in counts.items() if 0x400000<=k<=0x4000A0),
    "udiv_site_counts": {hex(k):counts[k] for k in sorted(sites)},
    "udiv_total": sum(counts[k] for k in sites),
    "distinct_trial_site_operands": len(tested),
    "trial_operands_for_returned_words": len(family),
    "stored_and_returned_words": count,
},indent=2))

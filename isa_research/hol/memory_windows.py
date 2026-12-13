"""Normalize concrete memory assignments printed by the HOL kernel.

This parser is outside HOL. It checks every natively solved memory window and
reports an open row if it encounters an unrecognized memory assignment.
"""
import argparse
import csv
import re
from pathlib import Path

WRITE = re.compile(r"write \(memory :> bytes(8|16|32|64|128|256|512) \(word (\d+)\)\) \(word (\d+)\)")
MASK = (1 << 64) - 1
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("steps", type=Path)
parser.add_argument("dest", type=Path)
args = parser.parse_args()
with args.steps.open() as source, args.dest.open("w") as output:
    rows = csv.DictReader(source, delimiter="\t")
    out = csv.writer(output, delimiter="\t", lineterminator="\n")
    out.writerow(["word","seed","normalization","probe_bytes64_decimal","writes_addr_lehex"])
    for row in rows:
        word, seed, effect = row["word"], int(row["seed"]), row["full_update_or_error"]
        if row["outcome"] != "singleton":
            out.writerow([word,seed,row["outcome"],"",""])
            continue
        matches = WRITE.findall(effect)
        if len(matches) != effect.count("write (memory :>"):
            out.writerow([word,seed,"open nonliteral memory update","",""])
            continue
        pc = 0x400000
        mem = {pc+i:b for i,b in enumerate(int(word,16).to_bytes(4,"little"))}
        patches = []
        for bits, address, value in reversed(matches):
            payload = int(value).to_bytes(int(bits) // 8, "little")
            address = int(address)
            patches.append(f"{address:016x}/{payload.hex()}")
            for i,b in enumerate(payload):
                mem[(address+i) & MASK] = b
        probe = 13 if seed == 0 else MASK - 12
        result = int.from_bytes(bytes(mem.get((probe+i)&MASK,165) for i in range(8)),"little")
        native = row["probe_bytes64_decimal"]
        if native != "?" and result != int(native):
            raise ValueError((word,seed,native,result,patches))
        out.writerow([word,seed,"kernel projection" if native != "?" else "parsed kernel update",
                      result," ".join(patches)])

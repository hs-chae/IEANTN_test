"""Validate original Lean and HOL decisions and immediate masks for every field tuple."""

import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import re


def rows(path):
    opened = path.open() if path.exists() else gzip.open(Path(str(path) + ".gz"), "rt")
    with opened as f:
        return list(csv.DictReader(f, delimiter="\t"))


def check(inputs, dm, hol):
    params, lean, original = map(rows, (inputs, dm, hol))
    if not len(params) == len(lean) == len(original) == 16384:
        raise ValueError("parameter coverage")
    counts = Counter()
    for p, d, h in zip(params, lean, original, strict=True):
        if p["word"] != h["word"] or p["word"] != d["word"]:
            raise ValueError("raw word ordering mismatch")
        status = p["status"]
        if (d["result"] == "accepted") != (status == "canonical"):
            raise ValueError(("Lean", p, d))
        if (h["status"] == "accepted") != (status != "reserved"):
            raise ValueError(("HOL", p, h))
        if status != "reserved" and int(h["mask_hex"], 16) != int(p["arm_mask"], 16):
            raise ValueError(("HOL mask", p, h))
        if d["result"] == "accepted":
            m = re.search(r"(0x[0-9a-f]+)#64$", d["ast"])
            width = 32 if p["sf"] == "0" else 64
            if not m or int(m[1], 16) % (1 << width) != int(p["arm_mask"], 16):
                raise ValueError(("Lean mask", p, d))
        counts[status] += 1
    return {
        "field_tuples": dict(counts),
        "per_field_opcode_register_choices": 4096,
        "arm_allocated_original_lean_rejected": counts["alias"] * 4096,
        "accepted_mask_disagreements": 0,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("parameters", "dm", "hol"):
        parser.add_argument(k, type=Path)
    a = parser.parse_args()
    print(json.dumps(check(a.parameters, a.dm, a.hol), sort_keys=True, indent=2))

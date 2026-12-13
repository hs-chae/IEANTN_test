#!/usr/bin/env python3
"""Extract selected rules from the tagged DDI 0626 EAC1 AslSpec publication."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

parser = argparse.ArgumentParser()
parser.add_argument("herd", type=Path)
parser.add_argument("output", type=Path)
args = parser.parse_args()
rev = "66820445b78246a5c3672c798b8297dd612d1687"
raw = subprocess.check_output(["git", "-C", str(args.herd), "show", f"{rev}:asllib/doc/asl.spec"])
if hashlib.sha256(raw).hexdigest() != "c8b943b6ba9e11dd5eb27cbae51f2b10be0aaa8182ef2fc5521936db93636bd3":
    raise ValueError("wrong DDI release")
lines = raw.decode().splitlines()
regions = {
    "notBits": (5374, 5380), "orBits": (5686, 5692), "andBits": (5694, 5700),
    "xorBits": (5702, 5708), "addBits": (5710, 5718), "empty": (5665, 5672),
    "badWidth": (5659, 5663), "addInt": (5740, 5746), "unsigned": (5821, 5834),
    "binLiteral": (5881, 5887), "unLiteral": (5852, 5857),
}
with args.output.open("w") as output:
    output.write("namespace AslClosure.DDI.Input\n")
    for name, (lo, hi) in regions.items():
        output.write(f"def {name} : List String := {json.dumps(lines[lo-1:hi])}\n")
    output.write("end AslClosure.DDI.Input\n")

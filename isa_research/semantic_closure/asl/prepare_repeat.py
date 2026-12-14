#!/usr/bin/env python3
"""Acquire the loop-guard conventions from the historical ASLi and published EAC1."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

from prepare import REV

asli, herd, output = map(Path,sys.argv[1:])
eac = "66820445b78246a5c3672c798b8297dd612d1687"
inputs = [
    ("grammar",asli,REV,"asl.ott","935369dd7448bcfbe003eb6310d5818827bb76b09b7a55d46c08231203849c28",652,652),
    ("typed",asli,REV,"tcheck.ml","83f272f49e22ec634761506d707cc301f0828233334826a8698ea9585951fbfc",1960,1963),
    ("historical",asli,REV,"eval.ml","52c0f18436a82f5bac67eafcd1fa578051a58110fc358fac65022bc6057fc9bd",721,727),
    ("repeatArm",herd,eac,"asllib/doc/asl.spec","c8b943b6ba9e11dd5eb27cbae51f2b10be0aaa8182ef2fc5521936db93636bd3",9787,9816),
    ("decideLoop",herd,eac,"asllib/doc/asl.spec","c8b943b6ba9e11dd5eb27cbae51f2b10be0aaa8182ef2fc5521936db93636bd3",10089,10109),
]
with output.open("w") as out:
    out.write("namespace AslClosure.Ports.RepeatInputs\n")
    for name,repo,rev,file,digest,first,last in inputs:
        raw = subprocess.check_output(["git","-C",str(repo),"show",f"{rev}:{file}"])
        if hashlib.sha256(raw).hexdigest() != digest: raise ValueError(file)
        rows = [r.strip() for r in raw.decode().splitlines()[first-1:last]]
        out.write(f"def {name} : List String := {json.dumps(rows)}\n")
    out.write("end AslClosure.Ports.RepeatInputs\n")

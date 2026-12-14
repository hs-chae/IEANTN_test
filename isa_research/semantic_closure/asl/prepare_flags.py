#!/usr/bin/env python3
"""Acquire the original walker, record declarations, and pinned ASLi initialization rules."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys
import xml.etree.ElementTree as ET

from prepare import FILES, REV
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "binary_lcm/asl/source"))
from dom import ranges

source, asli, output = map(Path, sys.argv[1:])
data = source.read_bytes()
if hashlib.sha256(data).hexdigest() != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("shared XML")
root = ET.fromstring(data)
spans = dict(zip(root.iter(), ranges(data), strict=True))
with output.open("w") as out:
    out.write("import ASL.DecodeSharedDocument\nnamespace AslClosure.Ports.FlagInputs\n")
    for suffix,name in (("/AArch64.TranslationTableWalk","walk"),("/DescriptorUpdate","flags"),("/TLBRecord","record")):
        element, = [e for e in root.iter("ps") if e.get("name","").endswith(suffix)]
        a,b = spans[element]
        fragment = data[a:b]
        text = "".join(ET.fromstring(fragment).find("pstext").itertext())
        out.write(f"def {name}Span : Nat × Nat := ({a},{b})\n")
        out.write(f"def {name}Raw : String := {json.dumps(fragment.decode())}\n")
        if name == "walk":
            lines = text.splitlines()
            start, = [i for i,line in enumerate(lines) if line.strip() == "if desc<10> == '0' then"]
            stop, = [i for i,line in enumerate(lines) if line.strip() == "result.descupdate.descaddr = descaddr;"]
            out.write(f"def updates : List String := {json.dumps(lines[start:stop+1])}\n")
        else:
            out.write(f"def {name} : List String := {json.dumps(text.splitlines())}\n")
    for name,file,first,last in (("declaration","eval.ml",618,619),("localRecord","eval.ml",323,334),
            ("booleanGuard","value.ml",88,92),("branch","eval.ml",663,675)):
        data = subprocess.check_output(["git","-C",str(asli),"show",f"{REV}:{file}"])
        if hashlib.sha256(data).hexdigest() != FILES[file]:
            raise ValueError(file)
        rows = [x.strip() for x in data.decode().splitlines()[first-1:last]]
        out.write(f"def {name} : List String := {json.dumps(rows)}\n")
    out.write("end AslClosure.Ports.FlagInputs\n")

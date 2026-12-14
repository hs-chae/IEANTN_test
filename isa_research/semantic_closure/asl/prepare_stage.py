#!/usr/bin/env python3
"""Bind the complete 2019 translation helper bodies to byte ranges in the pinned release."""
import hashlib
import json
import sys
import xml.etree.ElementTree as ET
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "binary_lcm/asl/source"))
from dom import ranges

source, destination = map(Path, sys.argv[1:])
raw = source.read_bytes()
if hashlib.sha256(raw).hexdigest() != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("unknown shared pseudocode release")
root = ET.fromstring(raw)
spans = dict(zip(root.iter(), ranges(raw), strict=True))
names = ["FirstStageTranslate", "CheckAndUpdateDescriptor", "CheckPermission", "AccessIsPrivileged", "AccessUsesEL"]
with destination.open("w") as output:
    output.write("import ASL.DecodeSharedDocument\nnamespace AslClosure.Ports.StageBodies\n")
    for name in names:
        suffix = "/AArch64." + name
        element, = [p for p in root.iter("ps") if p.get("name", "").endswith(suffix)]
        first, last = spans[element]
        fragment = raw[first:last]
        reopened = ET.fromstring(fragment)
        text = "".join(reopened.find("pstext").itertext())
        if text != "".join(element.find("pstext").itertext()):
            raise ValueError(f"{name} byte range")
        ident = name[:1].lower() + name[1:]
        output.write(f"def {ident}Span : Nat × Nat := ({first},{last})\n")
        output.write(f"def {ident}Raw : String := {json.dumps(fragment.decode('utf-8'))}\n")
        output.write(f"def {ident} : List String := {json.dumps(text.split(chr(10)))}\n")
    output.write("end AslClosure.Ports.StageBodies\n")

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
            # Character-for-character rows used by the regular two-level walk.
            keys = ["grainsize = 12;", "stride = grainsize - 3;",
                    "level = 4 - (1 + ((inputsize - grainsize - 1) DIV stride));",
                    "addrselectbottom = (3-level)*stride + grainsize;",
                    "bits(52) index = ZeroExtend(inputaddr<addrselecttop:addrselectbottom>:'000');",
                    "descaddr.paddress.address = baseaddress OR index;",
                    "desc = _Mem[descaddr2, 8, accdesc];",
                    "baseaddress = ZeroExtend(desc<47:grainsize>:Zeros(grainsize));",
                    "outputaddress = ZeroExtend(desc<47:addrselectbottom>:inputaddr<addrselectbottom-1:0>);",
                    "xn = desc<54>;", "pxn = desc<53>;", "ap = desc<7:6>:'1';",
                    "result.GP = desc<50>;", "result.addrdesc.paddress.address = outputaddress;"]
            selected = []
            for key in keys:
                match = [l for l in lines if l.split("//")[0].strip() == key]
                if not match:
                    raise ValueError(key)
                selected.append(match[0])
            attribute_keys = ("sh = desc<9:8>;", "memattr = desc<5:2>;",
                              "result.addrdesc.memattrs = AArch64.S1AttrDecode(sh, memattr<2:0>, acctype);")
            attrs = []
            for key in attribute_keys:
                row, = [l for l in lines if l.split("//")[0].strip() == key]
                attrs.append(row)
            out.write(f"def attrRows : List String := {json.dumps(attrs)}\n")
            out.write(f"def tableRows : List String := {json.dumps(selected)}\n")
        else:
            out.write(f"def {name} : List String := {json.dumps(text.splitlines())}\n")
    for name,file,first,last in (("bitAlias","prelude.asl",15,15),("declaration","eval.ml",618,619),("localRecord","eval.ml",323,334),
            ("booleanGuard","value.ml",88,92),("branch","eval.ml",663,675)):
        data = subprocess.check_output(["git","-C",str(asli),"show",f"{REV}:{file}"])
        if hashlib.sha256(data).hexdigest() != FILES[file]:
            raise ValueError(file)
        rows = [x.strip() for x in data.decode().splitlines()[first-1:last]]
        out.write(f"def {name} : List String := {json.dumps(rows)}\n")
    out.write("end AslClosure.Ports.FlagInputs\n")

#!/usr/bin/env python3
"""Acquire the pinned 2019 register-field XML slices and shared hardware declarations."""
import argparse
import hashlib
import json
import re
import subprocess
import tarfile
import sys
import xml.etree.ElementTree as ET
from pathlib import Path
from prepare import FILES, REV

ap = argparse.ArgumentParser()
ap.add_argument("shared", type=Path)
ap.add_argument("sysreg", type=Path)
ap.add_argument("asli", type=Path)
ap.add_argument("output", type=Path)
args = ap.parse_args()
def digest(data):
    return hashlib.sha256(data).hexdigest()
shared = args.shared.read_bytes()
if digest(shared) != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("unrecognized shared_pseudocode.xml")
if digest(args.sysreg.read_bytes()) != "0af9c75ba38575142faef9f40a688d7ae18753138164940f8d9447d3df1d6f97":
    raise ValueError("unrecognized 2019-12 SysReg release")
sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "binary_lcm/asl/source"))
from dom import ranges

document = ET.fromstring(shared)
spans = dict(zip(document.iter(), ranges(shared), strict=True))


def xml_node(e):
    start, end = spans[e]
    attrs = "[" + ",".join(f"({json.dumps(k)},{json.dumps(v)})" for k, v in e.attrib.items()) + "]"
    kids = "[" + ",".join(xml_node(c) for c in e) + "]"
    return (f"(.element {json.dumps(e.tag)} {attrs} {json.dumps(e.text or '')} "
            f"{json.dumps(e.tail or '')} {start} {end-start} (some {kids}))")

symbols = {
    "control": "aarch64/functions/sysregisters/SCTLR",
    "regime": "shared/translation/translation/S1TranslationRegime",
    "physical": "shared/functions/memory/_Mem",
}
members = [
    "3bdb7eed6e2194424d4425b470aefa7a33b013a571e1afd2f10c2af7684e209b",
    "6d0254f5cd05a0a34f9e6d846317817c54760b1047946c4db360844a0aeb5da8",
    "086a9ae4e2dce68395a46bad0de3eafbd91f5aca72ea33a763c32da5a46e0a57",
]
with args.output.open("w") as out, tarfile.open(args.sysreg) as archive:
    out.write("import ASL.DecodeXML\nnamespace AslClosure.Ports.Input\nopen BinaryLCM.ASL\n")
    for fn,label,begin,end in (("eval.ml","initType",342,342),("value.ml","initCall",394,395)):
        data = subprocess.check_output(["git","-C",str(args.asli),"show",f"{REV}:{fn}"])
        if digest(data) != FILES[fn]:
            raise ValueError(fn)
        lines = [x.strip() for x in data.decode().splitlines()[begin-1:end]]
        out.write(f"def {label} : List String := {json.dumps(lines)}\n")
    for name, symbol in symbols.items():
        hits = [s for s in document.iter("ps") if s.get("name") == symbol]
        if len(hits) != 1:
            raise ValueError(symbol)
        if name == "physical":
            elem = hits[0]
            start, end = spans[elem]
            reopened = ET.fromstring(shared[start:end])
            if ET.tostring(reopened) != ET.tostring(ET.fromstring(ET.tostring(elem))):
                raise ValueError("physical node span")
            out.write(f"def rawNode : String := {json.dumps(shared[start:end].decode())}\n")
            out.write(f"def node : XML.Element := {xml_node(elem)}\n")
        raw = "".join(hits[0].itertext()).strip()
        out.write(f"def {name} : String := {json.dumps(raw)}\n")
    out.write("def fields : List (String × String × String × List String) := [\n")
    rows = []
    for idx, expected in enumerate(members, 1):
        member = f"SysReg_xml_v86A-2019-12/AArch64-sctlr_el{idx}.xml"
        data = archive.extractfile(member).read()
        if digest(data) != expected:
            raise ValueError(member)
        reg = ET.fromstring(data)
        reg_spans = dict(zip(reg.iter(), ranges(data), strict=True))
        raw = data.decode()
        name = f"<reg_short_name>{reg.findtext('.//reg_short_name')}</reg_short_name>"
        if raw.count(name) != 1:
            raise ValueError(name)
        for group in reg.iter("fields"):
            cond = group.findtext("fields_condition") or ""
            size = group.get("length")
            selected = []
            for field in group.findall("field"):
                key = field.findtext("field_name")
                if key not in ("A","EE","E0E"):
                    continue
                tags = ("field_name","field_msb","field_lsb")
                patterns = [f"<{t}>{field.findtext(t)}</{t}>" for t in tags]
                begin, end = reg_spans[field]
                field_raw = data[begin:end].decode()
                match = re.search(r"\s*".join(map(re.escape,patterns)),field_raw)
                if match is None:
                    raise ValueError((member,key))
                selected.append(match.group(0))
            rows.append(f"({json.dumps(name)},{json.dumps(size)},{json.dumps(cond)},{json.dumps(selected)})")
    out.write(",\n".join(rows) + "]\nend AslClosure.Ports.Input\n")

#!/usr/bin/env python3
"""Read contiguous table-walker blocks and EL1 translation-control fields."""
import hashlib
import json
from pathlib import Path
import sys
import tarfile
import xml.etree.ElementTree as ET


def checked(data, digest):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError("input digest mismatch")
    return ET.fromstring(data)


source, sysreg, output = map(Path, sys.argv[1:])
raw = source.read_bytes()
root = checked(raw, "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a")
walk, = [s for s in root.iter("ps") if s.get("name") == "aarch64/translation/walk/AArch64.TranslationTableWalk"]
rows = "".join(walk.find("pstext").itertext()).splitlines()
member = "SysReg_xml_v86A-2019-12/AArch64-tcr_el1.xml"
with tarfile.open(sysreg) as archive:
    data = archive.extractfile(member).read()
reg = checked(data, "c548faddd54123f90be29ebff6df5fbdad93caad4c863efd23266538f1de6f9f")
group, = reg.iter("fields")
if reg.findtext(".//reg_short_name") != "TCR_EL1" or group.get("length") != "64" or group.find("fields_condition") is not None:
    raise ValueError("TCR_EL1 field bank")
names = set("T0SZ TG0 EPD0 E0PD0 NFD0 SH0 ORGN0 IRGN0 HPD0 IPS HA HD TBI0 TBI1".split())
fields = []
for f in group.findall("field"):
    name = f.findtext("field_name")
    if name in names:
        parts = [(s, f.findtext(s)) for s in ("field_name", "field_msb", "field_lsb")]
        fields.append("\n".join(f"<{s}>{v}</{s}>" for s, v in parts))
if len(fields) != len(names):
    raise ValueError("TCR fields")

with output.open("w") as out:
    out.write("namespace AslClosure.Ports.WalkInputs\n")
    out.write(f"def whole : List String := {json.dumps(rows)}\n")
    for name, first, last in [
        ("low", "inputsize = 64 - UInt(TCR_EL1.T0SZ);",
         "hierattrsdisabled = AArch64.HaveHPDExt() &&  TCR_EL1.HPD0 == '1';"),
        ("common", "ps = TCR_EL1.IPS;", "update_AP = HaveDirtyBitModifierExt() && update_AF && TCR_EL1.HD == '1';"),
        ("grain", "if largegrain then", "level = 4 - (1 + ((inputsize - grainsize - 1) DIV stride));"),
        ("base", "case ps of", "addrselecttop = inputsize - 1;"),
    ]:
        first_idx = next(i for i, l in enumerate(rows) if l.split("//")[0].strip() == first)
        last_idx, = [i for i, l in enumerate(rows) if i >= first_idx and l.split("//")[0].strip() == last]
        out.write(f"def {name} : List String := {json.dumps(rows[first_idx:last_idx+1])}\n")
    sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "binary_lcm/asl/source"))
    from dom import ranges
    spans = dict(zip(root.iter(), ranges(raw), strict=True))
    for key, proc in (("shortHints", "ShortConvertAttrsHints"), ("walkDecode", "WalkAttrDecode"),
                      ("secure", "IsSecure"), ("host", "ELIsInHost"), ("secureEL2", "IsSecureEL2Enabled"),
                      ("ptw", "CreateAccessDescriptorPTW"), ("mpam", "GenMPAMcurEL"), ("defMpam", "DefaultMPAMinfo"),
                      ("haveMpam", "HaveMPAMExt"), ("haveEMpam", "HaveEMPAMExt"), ("haveNv", "HaveNVExt"), ("cnp", "HaveCommonNotPrivateTransExt"),
                      ("afFault", "AArch64.AccessFlagFault")):
        element, = [s for s in root.iter("ps") if s.get("name", "").endswith("/" + proc)]
        a, b = spans[element]
        fragment = raw[a:b]
        lines = "".join(ET.fromstring(fragment).find("pstext").itertext()).splitlines()
        out.write(f"def {key}Span : Nat × Nat := ({a},{b})\n")
        out.write(f"def {key}Raw : String := {json.dumps(fragment.decode())}\n")
        out.write(f"def {key} : List String := {json.dumps(lines)}\n")
    first, = [n for n, row in enumerate(rows) if row.strip() == "// First stage translation"]
    stop, = [n for n, row in enumerate(rows) if row.strip() == "// Second stage translation"]
    if rows[first-1].strip() != "if !secondstage then" or rows[stop-1].strip() != "else":
        raise ValueError("first stage branch boundaries")
    out.write(f"def firstStage : List String := {json.dumps(rows[first-1:stop-1])}\n")
    repeat, = [n for n, row in enumerate(rows) if row.strip() == "repeat"]
    until, = [n for n, row in enumerate(rows) if row.strip() == "until blocktranslate;"]
    nv, = [row for row in rows[:repeat] if row.strip().startswith("apply_nvnv1_effect = ")]
    out.write(f"def nvSetup : String := {json.dumps(nv)}\n")
    out.write(f"def post : List String := {json.dumps(rows[until+1:])}\n")
    out.write(f"def loopBody : List String := {json.dumps(rows[repeat+1:until])}\n")
    out.write(f"def fields : List String := {json.dumps(fields)}\n")
    out.write("end AslClosure.Ports.WalkInputs\n")

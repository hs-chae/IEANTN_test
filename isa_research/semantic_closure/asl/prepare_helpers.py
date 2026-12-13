#!/usr/bin/env python3
"""Bind historical ASLi clauses and two official enum declarations without redistributing XML."""
import argparse
import hashlib
import json
import re
import subprocess
import xml.etree.ElementTree as ET
from pathlib import Path
from prepare import REV, FILES

p = argparse.ArgumentParser()
p.add_argument("legacy", type=Path)
p.add_argument("xml", type=Path)
p.add_argument("out", type=Path)
args = p.parse_args()
sources = {}
for filename in ("eval.ml", "value.ml", "primops.ml"):
    data = subprocess.check_output(["git", "-C", str(args.legacy), "show", f"{REV}:{filename}"])
    if hashlib.sha256(data).hexdigest() != FILES[filename]:
        raise ValueError(filename)
    sources[filename] = data.decode().splitlines()
regions = {
    "primDispatch": ("value.ml",223,319), "args": ("eval.ml",312,313),
    "specialHeads": ("eval.ml",464,500), "primGate": ("eval.ml",756,774),
    "valueResult": ("eval.ml",786,793), "normalApp": ("eval.ml",501,505), "getFun": ("eval.ml",262,266),
    "readVar": ("eval.ml", 249, 253), "findScope": ("eval.ml", 236, 247),
    "setVar": ("eval.ml", 255, 260), "declare": ("eval.ml", 192, 197),
    "localNest": ("eval.ml", 175, 190), "topNest": ("eval.ml", 158, 173),
    "stmtBlock": ("eval.ml", 612, 613), "initialized": ("eval.ml",620,622), "unpred": ("eval.ml",641,642),
    "assignment": ("eval.ml",626,628), "returnValue": ("eval.ml",633,635),
    "caseStmt": ("eval.ml",675,691), "callBody": ("eval.ml",774,781),
    "exprVar": ("eval.ml",459,460), "lhsVar": ("eval.ml",534,535),
    "literalPat": ("eval.ml",392,392), "eqBits": ("value.ml",366,367),
    "compareBits": ("primops.ml",155,155), "enumDecl": ("eval.ml",921,929),
}
xml = args.xml.read_bytes()
# Same uncompressed archive member as the predecessor's licensed XML cache.
if hashlib.sha256(xml).hexdigest() != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("unexpected shared pseudocode")
root = ET.fromstring(xml)
with args.out.open("w") as f:
    f.write("namespace AslClosure.Legacy.Input\n")
    for name, (file, lo, hi) in regions.items():
        f.write(f"def {name} : List String := {json.dumps(sources[file][lo-1:hi])}\n")
    for name, symbol in (("levels", "shared/functions/system/EL0"),
                         ("shiftEnum", "aarch64/instrs/integer/shiftreg/ShiftType"),
                         ("extendEnum", "aarch64/instrs/extendreg/ExtendType")):
        sections = [e for e in root.iter("ps") if e.get("name") == symbol]
        if len(sections) != 1:
            raise ValueError(symbol)
        text = "".join(sections[0].itertext()).strip()
        f.write(f"def {name} : String := {json.dumps(text)}\n")
    # The proof stored for each row checks its complete source against a literal-name
    # first discriminator. No evaluation of the RHS is required for an unequal name.
    f.write("structure DispatchRow where\n  raw : String\n  key : String\n  suffix : String\n")
    f.write("  shape : raw = " + json.dumps('    | ("') + " ++ key ++ " + json.dumps('",') + " ++ suffix\n")
    f.write("  simple : key.toList.all (fun c => c.isAlphanum || c == '_') = true\n")
    code = sources["value.ml"][224:317]
    rows = []
    for line in code:
        if not line or line.strip() in ("(* The remaining primops all have side effects *)", "(* No function matches *)"):
            continue
        m = re.fullmatch(r'    \| \("([A-Za-z_0-9]+)",(.*)', line)
        if not m:
            raise ValueError(line)
        key, rhs = m.groups()
        name = "clause" + str(len(rows))
        rows.append(name)
        f.write(f"private def {name} : DispatchRow := ⟨{json.dumps(line)}, {json.dumps(key)}, {json.dumps(rhs)}, by decide +kernel, by decide +kernel⟩\n")
    f.write("def clauses : List DispatchRow := [" + ", ".join(rows) + "]\n")
    f.write("end AslClosure.Legacy.Input\n")

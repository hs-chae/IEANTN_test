#!/usr/bin/env python3
"""Load archived OCaml checker, expression, and uninitialized-scalar clauses."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path
from prepare import FILES, REV

ap = argparse.ArgumentParser()
ap.add_argument("source", type=Path)
ap.add_argument("output", type=Path)
args = ap.parse_args()
hashes = dict(FILES, **{
    "tcheck.ml": "83f272f49e22ec634761506d707cc301f0828233334826a8698ea9585951fbfc",
    "asl_utils.ml": "da78623aaab2ce4c61865796c6c5cf1462701e1e5a756b1f50dc3a5a867dc797",
    "asl_visitor.ml": "59d4b936dbff96f2596386625484fb64f089b196e87a8155a3b76e154f6418fb",
})
spans = {
    "tcheck.ml": {"boolType": (46,46), "emit": (506,507), "implicit": (590,607),
                  "fresh": (1693,1697), "body": (1980,1985)},
    "asl_utils.ml": {"free": (169,177), "deps": (184,187)},
    "asl_visitor.ml": {"constructor": (206,209)},
    "eval.ml": {"scopeDecl": (618,619), "uninit": (323,334), "field": (444,445),
                "slice": (450,456), "indices": (414,421), "andBranch": (468,474),
                "ifStmt": (663,674)},
    "value.ml": {"getField": (142,146), "extract": (332,337)},
    "primops.ml": {"notBool": (21,21), "compare": (155,156), "extractOp": (185,191)},
    "prelude.asl": {"booleans": (172,173), "comparisons": (182,183)},
}
with args.output.open("w") as out:
    out.write("namespace AslClosure.Legacy.ConditionInput\n")
    for fn, sections in spans.items():
        data = subprocess.check_output(["git", "-C", str(args.source), "show", f"{REV}:{fn}"])
        if hashlib.sha256(data).hexdigest() != hashes[fn]:
            raise ValueError(fn)
        lines = data.decode().splitlines()
        for name, (lo, hi) in sections.items():
            out.write(f"def {name} : List String := {json.dumps(lines[lo-1:hi])}\n")
    out.write("end AslClosure.Legacy.ConditionInput\n")

#!/usr/bin/env python3
"""Acquire original legacy and EAC1 clauses from their pinned git objects."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys

legacy, herd, output = map(Path,sys.argv[1:])
asli = "5565e7c78abb72a317940aafdd18b6be845b6640"
eac1 = "66820445b78246a5c3672c798b8297dd612d1687"
selections = [
    (legacy,asli,"asl.ott","grammar",553,554),
    (legacy,asli,"asl.ott","functionHeader",242,242),
    (legacy,asli,"asl.ott","tupleType",432,432),
    (legacy,asli,"asl.ott","parentheses",745,746),
    (legacy,asli,"tcheck.ml","parenthesesType",1442,1444),
    (herd,eac1,"asllib/Parser0.mly","emptyFunction",450,457),
    (herd,eac1,"asllib/Parser0.mly","makeFunction",53,57),
    (herd,eac1,"asllib/Parser0.mly","publishedParens",369,379),
    (legacy,asli,"tcheck.ml","typing",1893,1906),
    (legacy,asli,"eval.ml","statements",633,637),
    (legacy,asli,"eval.ml","sequence",612,613),
    (legacy,asli,"eval.ml","tuple",506,508),
    (legacy,asli,"eval.ml","protect",728,733),
    (legacy,asli,"eval.ml","funcBoundary",786,793),
    (legacy,asli,"eval.ml","procBoundary",796,803),
    (herd,eac1,"asllib/doc/asl.spec","published",9880,9902),
    (herd,eac1,"asllib/doc/asl.spec","operandList",10179,10190),
    (herd,eac1,"asllib/doc/asl.spec","returnWrites",10203,10222),
    (herd,eac1,"asllib/doc/asl.spec","publishedTypes",9353,9377),
    (herd,eac1,"asllib/Interpreter.ml","bindContinue",261,267),
    (herd,eac1,"asllib/Interpreter.ml","reference",1175,1192),
    (herd,eac1,"asllib/Interpreter.ml","seqReference",1195,1197),
    (herd,eac1,"asllib/Parser0.mly","parser0",654,654),
]
with output.open("w") as out:
    out.write("namespace EarlyReturn.Input\n")
    for repo, rev, file, name, first, last in selections:
        blob = subprocess.check_output(["git","-C",repo,"show",f"{rev}:{file}"])
        code = [s.strip() for s in blob.decode().splitlines()[first-1:last]]
        out.write(f"def {name} : List String := {json.dumps(code)}\n")
        out.write(f"def {name}Hash : String := {json.dumps(hashlib.sha256(blob).hexdigest())}\n")
    out.write("end EarlyReturn.Input\n")

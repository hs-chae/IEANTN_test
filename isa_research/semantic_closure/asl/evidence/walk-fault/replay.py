#!/usr/bin/env python3
"""Evaluate complete, original Arm fault constructors on the historical ASLi."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import xml.etree.ElementTree as ET


def sha(data):
    return hashlib.sha256(data).hexdigest()


source, interpreter = (Path(arg).resolve() for arg in sys.argv[1:])
pin = "5565e7c78abb72a317940aafdd18b6be845b6640"
raw = source.read_bytes()
if sha(raw) != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("wrong Arm release")
if subprocess.check_output(["git", "-C", interpreter, "rev-parse", "HEAD"], text=True).strip() != pin:
    raise ValueError("wrong ASLi release")
for name in ("eval.ml", "value.ml", "prelude.asl", "asl.ott", "asli.ml"):
    if (interpreter / name).read_bytes() != subprocess.check_output(["git", "-C", interpreter, "show", f"{pin}:{name}"]):
        raise ValueError(name)
root = ET.fromstring(raw)


def original(name):
    element, = (s for s in root.iter("ps") if s.get("name", "").endswith("/" + name))
    text = "".join(element.find("pstext").itertext())
    if name == "FaultRecord":
        text, _ = text.split("type PARTIDtype")
        if not text.rstrip().endswith("// Debug method of entry, from AArch32 only"):
            raise ValueError("incomplete FaultRecord declaration")
    return text


types = ["AccType", "Fault", "FullAddress", "FaultRecord"]
functions = ["AArch64.CreateFaultRecord", "AArch64.AccessFlagFault", "AArch64.TranslationFault", "AArch64.NoFault"]
program = "\n".join(original(name) for name in types + functions) + "\n"
cases = [
    ("AArch64.AccessFlagFault", "Fault_AccessFlag", 0, True, 3, "AccType_IFETCH", False, False, False),
    ("AArch64.AccessFlagFault", "Fault_AccessFlag", 0, True, 3, "AccType_NORMAL", True, False, False),
    ("AArch64.AccessFlagFault", "Fault_AccessFlag", 0x123456789abcd, False, 2, "AccType_PTW", False, True, True),
    ("AArch64.TranslationFault", "Fault_Translation", 0, True, 0, "AccType_NORMAL", False, False, False),
    ("AArch64.NoFault", "Fault_None", 0, False, 0, "AccType_NORMAL", False, False, False),
]
queries = []
expected = []
for function, status, ip, ns, level, access, write, second, s1 in cases:
    nsbit = int(ns)
    bits = f"{ip:052b}"
    wr, s2, walk = [str(v).upper() for v in (write, second, s1)]
    args = "" if function == "AArch64.NoFault" else f"'{bits}', {str(ns).upper()}, {level}, {access}, {wr}, {s2}, {walk}"
    queries.append(f"{function}({args})")
    expected.append(
        f"{{.acctype = {access}, .debugmoe = 4'0000', .domain = 4'0000', .errortype = 2'00', .extflag = 1'0', "
        f".ipaddress = {{.NS = 1'{nsbit}', .address = 52'{bits}'}}, .level = {level}, .s2fs1walk = {walk}, "
        f".secondstage = {s2}, .statuscode = {status}, .write = {wr}}}"
    )
with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp) / "faults.asl"
    path.write_text(program)
    run = subprocess.run([interpreter / "asli", path], cwd=interpreter,
                         input="\n".join(queries + [":quit", ""]), text=True, capture_output=True, check=True)
records = re.findall(r"^\{.*\}$", run.stdout, re.M)
if records != expected or run.stderr:
    raise ValueError((run.stdout, run.stderr))
print(json.dumps({"revision": pin, "source_sha256": sha(raw), "executable_sha256": sha((interpreter / "asli").read_bytes()),
                  "program_sha256": sha(program.encode()), "original_types": types, "complete_original_functions": functions,
                  "queries": queries, "records": records,
                  "scope": "Unchanged original procedure bodies, including UNKNOWN and the complete nested fault record; no MMU invocation."}, indent=2))

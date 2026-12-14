#!/usr/bin/env python3
"""Run the original ASLi against the acquired 2019 helper and all four init controls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile
import xml.etree.ElementTree as ET

parser = argparse.ArgumentParser()
parser.add_argument("shared", type=Path)
parser.add_argument("asli", type=Path)
args = parser.parse_args()
asli = args.asli.resolve()
here = Path(__file__).resolve().parent
pin = "5565e7c78abb72a317940aafdd18b6be845b6640"
digest = lambda data: hashlib.sha256(data).hexdigest()
if subprocess.check_output(["git", "-C", str(asli), "rev-parse", "HEAD"], text=True).strip() != pin:
    raise ValueError("wrong ASLi revision")
for file in ("eval.ml", "value.ml", "asl.ott", "asli.ml", "prelude.asl"):
    original = subprocess.check_output(["git", "-C", str(asli), "show", f"{pin}:{file}"])
    if original != (asli / file).read_bytes():
        raise ValueError(file)
shared = args.shared.read_bytes()
if digest(shared) != "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a":
    raise ValueError("wrong Arm release")
root = ET.fromstring(shared)
def body(name):
    element, = [e.find("pstext") for e in root.iter("ps") if e.get("name", "").endswith("/" + name)]
    return "".join(element.itertext())
names = ("Permissions", "DescriptorUpdate", "TLBRecord", "AArch64.CheckAndUpdateDescriptor")
source = "\n".join([(here / "environment.asl").read_text(), *(body(name) for name in names),
                    (here / "call.asl").read_text()])
# Both writes require an actual update request; every test returns/errors before reaching them.
adapted = source
for bit in ("10", "7"):
    left = f"desc<{bit}>"
    if adapted.count(left) != 1:
        raise ValueError("unexpected slice shape")
    adapted = adapted.replace(left, f"desc[{bit}]")
queries = "".join(f"TestDescriptor({a},{b})\n" for a, b in (
    ("FALSE", "FALSE"), ("TRUE", "FALSE"), ("FALSE", "TRUE"), ("TRUE", "TRUE"))) + ":quit\n"
with tempfile.TemporaryDirectory() as directory:
    def run(filename, program):
        path = Path(directory) / filename
        path.write_text(program)
        return subprocess.run([str(asli / "asli"),str(path)], cwd=asli, input=queries, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
    raw_run = run("raw.asl", source)
    slice_line = next(i for i,l in enumerate(source.splitlines(), 1) if "desc<10>" in l)
    if raw_run.returncode != 1 or f"line {slice_line} char " not in raw_run.stdout or "Parser error" not in raw_run.stdout:
        raise ValueError(raw_run.stdout)
    adapted_run = run("adapted.asl", adapted)
    line_no = lambda stmt: next(i for i,l in enumerate(adapted.splitlines(),1) if stmt in l)
    af, ap = line_no("if result.AF then"), line_no("if result.AP &&")
    error_lines = list(map(int,re.findall(r'line (\d+) char \d+ - line \d+ char \d+: Evaluation error: boolean expected',adapted_run.stdout)))
    if adapted_run.returncode or error_lines != [af,ap,af] or not adapted_run.stdout.rstrip().endswith("Fault_None"):
        raise ValueError(adapted_run.stdout)
    print(json.dumps(dict(asli=pin, executable_sha256=digest((asli/"asli").read_bytes()),
          source_sha256=digest(shared), raw_syntax_error=f"desc<10> at line {slice_line}", changed_slice_delimiters=2,
          parsed_helper="full CheckAndUpdateDescriptor", supplied_external_environment="environment.asl",
          cleared_fields=["neither","AF","AP","both"], outcomes=["AF boolean expected","AP boolean expected",
          "AF boolean expected","Fault_None"], executed_complete_translation_table_walk=False), indent=2))

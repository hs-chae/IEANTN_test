#!/usr/bin/env python3
"""Bind exact historical ASLi release fragments to source inputs for Lean."""
import argparse
import hashlib
import json
import subprocess
from pathlib import Path

REV = "5565e7c78abb72a317940aafdd18b6be845b6640"
FILES = {
    "prelude.asl": "27c90bd35439ae5afa7c99001bf9354a92fc654aa42b665a8ba943dd52a20414",
    "primops.ml": "ce17f7b8ebb3c910918ef1f8bb921ca0a589ef6473c024de2e074d96b6b277ae",
    "value.ml": "e7e9a08bf30f48df4b4b5acd9cfde3ba44e9a61bd6553a72b7251d3ad5753713",
    "eval.ml": "52c0f18436a82f5bac67eafcd1fa578051a58110fc358fac65022bc6057fc9bd",
}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("asli", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    inputs = {}
    for path, digest in FILES.items():
        data = subprocess.check_output(["git", "-C", str(args.asli), "show", f"{REV}:{path}"])
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"source mismatch in {path}")
        inputs[path] = data.decode().splitlines()
    def lines(path, first, last):
        return inputs[path][first - 1:last]
    declarations = {
        "prelude": lines("prelude.asl", 67, 91) + lines("prelude.asl", 229, 232),
        "dispatch": lines("value.ml", 223, 282),
        "constructor": lines("primops.ml", 124, 130),
        "constructor2": lines("primops.ml", 135, 142),
        "primitive": lines("primops.ml", 155, 168),
        "intCast": lines("primops.ml", 146, 150),
        "functionCall": lines("eval.ml", 786, 793),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("w") as out:
        out.write("import ASLLang.ArithmeticReader\nnamespace AslClosure.Source\n")
        out.write("open BinaryLCM.LanguageReference.Arithmetic\nset_option maxRecDepth 12000\n")
        out.write("structure Row where\n  raw : String\n  words : List String\n  lexical : SExpr.tokens raw = words\n")
        for name, raw in declarations.items():
            for i, line in enumerate(raw):
                out.write(f"private def {name}Row{i} : Row := ⟨{json.dumps(line)}, {json.dumps(line.split())}, by decide +kernel⟩\n")
            members = ", ".join(f"{name}Row{i}" for i in range(len(raw)))
            out.write(f"def {name} : List Row := [{members}]\n")
        out.write("end AslClosure.Source\n")

if __name__ == "__main__":
    main()

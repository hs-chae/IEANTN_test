#!/usr/bin/env python3
"""Discover every ASL return in every pseudocode section of the pinned A64 release."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tarfile
import xml.etree.ElementTree as ET


ARCHIVE = "723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65"
TOKEN = re.compile(r'//[^\n]*|/\*.*?\*/|"(?:[^"\\]|\\.)*"|\'[01xz ]*\'|[A-Za-z_][A-Za-z0-9_]*|[;]|.', re.S)
SLICE = re.compile(r"(?<=[A-Za-z0-9_)\]])<([A-Za-z0-9_:\[\]()*+,\s-]+)>")
FIELDS = re.compile(r"\.\s*<([A-Za-z_][A-Za-z0-9_, ]*)>")


def sha(value):
    return hashlib.sha256(value).hexdigest()


def returns(source):
    start = None
    for token in TOKEN.finditer(source):
        word = token.group()
        if word == "return":
            if start is not None:
                raise ValueError("unterminated return before another return")
            start = token.start()
            body = []
        if start is None:
            continue
        if word.startswith(("//", "/*")):
            body.append(" ")
        else:
            body.append(word)
        if word == ";":
            line = source.count("\n", 0, start) + 1
            column = start - (source.rfind("\n", 0, start) + 1)
            text = "".join(body).replace("\r", " ").replace("\n", " ").replace("\t", " ")
            yield line, column, text
            start = None
    if start is not None:
        raise ValueError(f"no semicolon after return: {source[start:start+90]}")


def historical_spelling(text):
    # Grouped fields and slices use square brackets in the historical grammar.
    text = FIELDS.sub(r".[\1]", text)
    return SLICE.sub(r"[\1]", text)


def census(archive, parser, prelude, out):
    if sha(archive.read_bytes()) != ARCHIVE:
        raise ValueError("changed release")
    if sha(prelude.read_bytes()) != "27c90bd35439ae5afa7c99001bf9354a92fc654aa42b665a8ba943dd52a20414":
        raise ValueError("changed historical prelude")
    rows, sections, members = [], 0, 0
    with tarfile.open(archive) as tar:
        for entry in tar:
            if not entry.isfile() or not entry.name.endswith(".xml"):
                continue
            root = ET.fromstring(tar.extractfile(entry).read())
            members += 1
            for i, section in enumerate(root.iter("pstext")):
                sections += 1
                source = "".join(section.itertext())
                for j, col, text in returns(source):
                    rows.append((entry.name,i,j,col,sha(source.encode()),sha(text.encode()),text))
    rows.sort(key=lambda row: row[:4])
    statements = [row[-1] for row in rows]
    def parse(texts):
        trial = subprocess.run([parser,prelude], input="\n".join(texts)+"\n", text=True, check=True, capture_output=True)
        kinds = trial.stdout.splitlines()
        if len(kinds) != len(texts) or trial.stderr:
            raise ValueError((len(kinds),len(texts),trial.stderr))
        return kinds
    raw_kinds = parse(statements)
    normalized = [historical_spelling(text) if kind=="parser-error" else text for text,kind in zip(statements,raw_kinds)]
    kinds = raw_kinds + parse(normalized)
    out.mkdir(parents=True,exist_ok=True)
    counts = Counter()
    with (out / "sites.tsv").open("w",newline="") as f:
        writer = csv.writer(f,delimiter="\t",lineterminator="\n")
        writer.writerow(["file","section_ordinal","line","column","section_sha256","statement_sha256","raw_ast","slices_ast"])
        for row,raw,adapted in zip(rows,kinds[:len(rows)],kinds[len(rows):],strict=True):
            writer.writerow((*row[:-1],raw,adapted))
            counts[raw,adapted] += 1
    (out / "exceptions.txt").write_text("\n".join(
        f"{r[0]}:{r[1]}:{r[2]} {r[-1]}" for r,k in zip(rows,kinds[len(rows):]) if k=="parser-error") + "\n")
    return {"archive_sha256":ARCHIVE,"xml_files":members,"pseudocode_sections":sections,
            "return_occurrences":len(rows),"distinct_statements":len(set(statements)),
            "ast_pairs":{a+" -> "+b:n for (a,b),n in sorted(counts.items())},
            "sites_sha256":sha((out/"sites.tsv").read_bytes())}


if __name__ == "__main__":
    p=argparse.ArgumentParser()
    p.add_argument("archive",type=Path); p.add_argument("parser",type=Path); p.add_argument("prelude",type=Path); p.add_argument("out",type=Path)
    a=p.parse_args()
    print(json.dumps(census(a.archive,a.parser,a.prelude,a.out),indent=2))

#!/usr/bin/env python3
"""Check rejection on an overlapping hierarchy row, a wrong page and a wrong operand."""
import argparse
import copy
import json
from xml.etree import ElementTree as ET
from pathlib import Path
from prepare import Projection, digest


def must_fail(fn, text):
    try:
        fn()
    except ValueError as err:
        if text not in str(err):
            raise
        return
    raise AssertionError(f"mutation unexpectedly accepted: {text}")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path, required=True, help="prepared Arm workspace")
    out = p.parse_args().out
    get = lambda file: (out/"xml"/file).read_bytes()
    index = ET.fromstring(get("encodingindex.xml"))
    rows = json.loads((out/"decodes.json").read_text())
    word = int(rows[0]["word"], 16)
    good = Projection(index, get)
    if good.decode(word) != rows[0]:
        raise ValueError("positive control failed")
    hierarchy = index.find("hierarchy")
    clone = copy.deepcopy(hierarchy.find("node[@groupname='dpreg']"))
    hierarchy.append(clone)
    must_fail(lambda: Projection(index, get).decode(word), "expected exactly one")
    hierarchy.remove(clone)
    page = rows[0]["file"]
    altered_page = ET.fromstring(get(page))
    sf = altered_page.find(".//encoding[@name='ORR_64_log_shift']/box[@name='sf']/c")
    if sf.text != "1":
        raise ValueError("cannot find 64-bit page guard")
    sf.text = "0"
    alt = lambda f: ET.tostring(altered_page) if f == page else get(f)
    must_fail(lambda: Projection(index, alt).decode(word), "encoding diagram mismatch")
    changed = good.decode(word ^ 1)
    if changed["encoding"] != rows[0]["encoding"] or changed["fields"]["Rd"] == rows[0]["fields"]["Rd"]:
        raise AssertionError("register bit flip escaped operand check")
    xml = bytearray(get("shared_pseudocode.xml"))
    xml[-4] ^= 1
    pinned = json.loads((out/"source-lock.json").read_text())
    if digest(xml) == pinned["member_sha256"]["shared_pseudocode.xml"]:
        raise AssertionError("changed file matched pinned member")
    print("PASS: overlapping hierarchy, contradicted page guard, register bit flip, altered XML bytes")


if __name__ == "__main__":
    main()

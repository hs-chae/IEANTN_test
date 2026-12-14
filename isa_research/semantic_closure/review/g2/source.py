"""Check the pinned normal XML files, rather than their similarly named OPT variants."""
import argparse
import hashlib
from pathlib import Path
import tarfile
import xml.etree.ElementTree as ET

ARCHIVE = "723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65"
MEMBERS = {
    "udiv.xml": "c98ea0baf6ed74f44c4cd1c2901f439481f9a6345c65cc9a37d3cadaf5c5054f",
    "shared_pseudocode.xml": "a6e491c9c4f1f8ef654fab54dabaa2e303ba2851e4681015588111d6c525c88a",
}


def sections(tree, name):
    return ["".join(node.itertext()).strip() for ps in tree.iter("ps") if ps.get("name") == name
            for node in ps.findall("pstext")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    archive = parser.parse_args().archive
    if hashlib.sha256(archive.read_bytes()).hexdigest() != ARCHIVE:
        raise ValueError("Arm release digest")
    with tarfile.open(archive, "r:gz") as files:
        trees = {}
        for name, expected in MEMBERS.items():
            data = files.extractfile("./ISA_A64_xml_v86A-2019-12/" + name).read()
            if hashlib.sha256(data).hexdigest() != expected:
                raise ValueError(name)
            trees[name] = ET.fromstring(data)
            print(name, expected)
    parts = sections(trees["udiv.xml"], "aarch64/instrs/integer/arithmetic/div")
    execute, = [part for part in parts if "RoundTowardsZero(" in part]
    clauses = ["operand1 = X[n];", "operand2 = X[m];", "if IsZero(operand2) then", "result = 0;",
               "result = RoundTowardsZero(Real(Int(operand1, unsigned)) / Real(Int(operand2, unsigned)));",
               "X[d] = result<datasize-1:0>;"]
    positions = [execute.index(c) for c in clauses]
    if positions != sorted(positions):
        raise ValueError("UDIV source clause order")
    shared, = sections(trees["shared_pseudocode.xml"], "aarch64/functions/memory/AArch64.MemSingle")
    if shared.count("if IsFault(memaddrdesc) then") != 2 or shared.count("AArch64.Abort(address, memaddrdesc.fault);") != 2:
        raise ValueError("MemSingle read/write fault handlers")
    print("six UDIV source clauses in order, both MemSingle fault paths call AArch64.Abort")
    print("archive", ARCHIVE)


if __name__ == "__main__":
    main()

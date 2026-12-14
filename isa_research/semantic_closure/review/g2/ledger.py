"""Match each frozen G2 site to physical ELF bytes and the exact reviewed proof domain."""
import argparse
import copy
import csv
import hashlib
import json
from pathlib import Path
import struct

HERE = Path(__file__).resolve().parent
CLOSURE = HERE.parents[1]
ROOT = CLOSURE.parents[1]
FROZEN = "9ce2308fcaf7b66d7784a8c2a44e056bd5d055b2371a4624560f9c22dbf03578"
UDIV = {15: (11, 2, 11), 21: (11, 12, 13), 25: (11, 12, 13)}
PARTIAL = {"OPEN", "IN_PROGRESS", "BLOCKED"}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def rows(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def make():
    scope_bytes = (CLOSURE / "SCOPE.json").read_bytes()
    if digest(scope_bytes) != FROZEN:
        raise ValueError("scope hash")
    scope = json.loads(scope_bytes)
    coverage = ROOT / "binary_lcm/asl/coverage.csv"
    if digest(coverage.read_bytes()) != scope["sources"]["binary_lcm/asl/coverage.csv"]:
        raise ValueError("coverage hash")
    image = (ROOT / "binary_lcm/image/primecover.elf").read_bytes()
    expected = scope["integer_artifact"]
    if len(image) != expected["bytes"] or digest(image) != expected["elf_sha256"]:
        raise ValueError("physical ELF mismatch")
    phoff = struct.unpack_from("<Q", image, 32)[0]
    size, count = struct.unpack_from("<HH", image, 54)
    segments = [struct.unpack_from("<IIQQQQQQ", image, phoff + size * index) for index in range(count)]
    code, = [image[off:off + length] for kind, flags, off, va, _, length, _, _ in segments
             if kind == 1 and flags == 5 and va == 0x400000]
    if digest(code) != expected["routine_sha256"]:
        raise ValueError("ELF routine hash")
    src = rows(coverage)
    physical_words = [v for v, in struct.iter_unpack("<I", code)]
    if len(physical_words) != 41 or len(src) != 41:
        raise ValueError("site count")
    sites = []
    divs = {}
    stores = []
    for i, (w, row) in enumerate(zip(physical_words, src, strict=True)):
        key = f"G2.site.{i}"
        selector = scope["obligations"][key]
        if (int(row["site"]), int(row["pc"], 16), int(row["little_endian_word"], 16)) != (i, 0x400000 + 4*i, w):
            raise ValueError(f"physical row {i}")
        if selector["domain"] != row["arm_encoding"] + " " + row["field_values"]:
            raise ValueError(f"field domain {i}")
        division = (w & 0xffe0fc00) == 0x9ac00800
        if division:
            divs[i] = (w >> 5 & 31, w >> 16 & 31, w & 31)
            fields = json.loads(row["field_values"])
            if divs[i] != tuple(fields[k] for k in ("Rn", "Rm", "Rd")):
                raise ValueError(f"UDIV fields at site {i}")
        if division != (row["xml_page"] == "udiv.xml"):
            raise ValueError(f"UDIV detector disagreement at {i}")
        store = row["xml_page"] == "str_reg_gen.xml"
        if store:
            stores.append(i)
        sites.append(dict(id=key, word=f"0x{w:08x}", root="G2Review.checked_store" if store else "G2Review.nonstore_edges",
                          division_root="G2Review.both_sources" if division else None))
    if divs != UDIV or stores != [34] or len(set(physical_words)) != 38:
        raise ValueError("physical partition")
    return dict(version=2, scope_sha256=FROZEN, elf_sha256=digest(image), routine_sha256=digest(code),
                projected_sites=41, projected_unique_words=38, aggregate_root="G2Review.all_sites",
                projected_nonstore_sites=40, projected_nonstore_unique_words=37,
                store_scope="All targets with PE alignment enforcement enabled, every represented byte and protection.",
                reached_udiv_sites=3, reached_udiv_unique_words=2, family_words=32768,
                projection="Both checked machines return the related successor or both return none.",
                whole_rows_promoted=[], sites=sites)


def check(receipt, ledger):
    if receipt != make():
        raise ValueError("receipt differs from frozen physical/site partition")
    for site in receipt["sites"]:
        key = site["id"]
        selected = [r for r in ledger if r["id"] == key]
        if len(selected) != 1 or selected[0]["status"] not in PARTIAL:
            raise ValueError(f"{key}: this review cannot certify whole-row status")
        if selected[0]["gate_dependencies"] != "G0,G1" or not selected[0]["remaining"]:
            raise ValueError(f"{key}: missing dependencies or open remainder")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    expected = make()
    if args.emit:
        print(json.dumps(expected, indent=2))
        return
    receipt = json.loads((HERE / "ledger.json").read_text())
    ledger = rows(CLOSURE / "obligations.csv")
    check(receipt, ledger)
    for name in ("promote_projection", "hide_dependency", "use_nonstore_proof_for_store", "drop_repeated_word"):
        altered, altered_ledger = copy.deepcopy(receipt), copy.deepcopy(ledger)
        row = next(r for r in altered_ledger if r["id"] == "G2.site.21")
        if name == "promote_projection":
            row["status"] = "PROVED_EQUIVALENCE"
        elif name == "hide_dependency":
            row["gate_dependencies"] = "G0"
        elif name == "use_nonstore_proof_for_store":
            altered["sites"][34]["root"] = "G2Review.nonstore_edges"
        else:
            altered["sites"].pop(25)
        try:
            check(altered, altered_ledger)
        except ValueError:
            print(f"REJECTED {name}")
        else:
            raise ValueError(f"accepted negative control {name}")
    print("41 checked ELF sites (38 distinct), 40 non-store and one all-address store; 3 UDIV sites, 0 whole-row promotions")


if __name__ == "__main__":
    main()

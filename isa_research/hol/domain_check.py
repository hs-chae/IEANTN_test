"""Audit every original HOL acceptance cell and sampled projection."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def table(path):
    opening = gzip.open if path.suffix == ".gz" else open
    with opening(path, "rt") as f:
        return list(csv.DictReader(f,delimiter="\t"))


def load_cells(folder):
    inventory = json.loads((HERE / "inventory.json").read_text())["decoder_branches"]
    domain = table(folder / "domain.tsv")
    controls = table(folder / "control_table.tsv")
    assert len(inventory) == len(domain) == len(controls) == 207
    cells = []
    for arm, row, truth in zip(inventory,domain,controls):
        assert int(truth["arm"]) == int(row["arm"]) == arm["index"]
        mask, value = (int(row[q], 16) for q in ("mask","value"))
        assert row["mask"] == arm["mask"] and row["value"] == arm["value"]
        assert row["control_fields"] == truth["control_fields_msb_first"]
        fields = {f["name"]: f for f in arm["fields"]}
        keep = [fields[n] for n in row["control_fields"].split(",") if n]
        bits = sum(f["width"] for f in keep)
        cube = 1 << (32-mask.bit_count())
        tests = 1 << bits
        allow,opens = [bytes.fromhex(truth[k]) for k in ["accept_lsb_first_hex","unresolved_lsb_first_hex"]]
        assert len(allow) == len(opens) == (tests+7)//8
        assert int.from_bytes(allow,"little") < 1 << tests
        assert int.from_bytes(opens,"little") < 1 << tests
        yes = int.from_bytes(allow,"little").bit_count()
        assert not any(opens) and int(row["unresolved_words"]) == 0
        assert (cube,bits,yes, tests-yes, yes*(cube//tests), (tests-yes)*(cube//tests)) == tuple(
            int(row[key]) for key in ("raw_words","control_bits","accepted_controls","rejected_controls","accepted_words","rejected_words"))
        cells.append((mask,value,keep,allow))
    for (m,v,_,_), (n,w,_,_) in itertools.combinations(cells,2):
        assert (v^w)&m&n
    return cells,domain


def classify(word,cells):
    for mask,value,fields,allow in cells:
        if word & mask == value:
            idx = 0
            for f in fields:
                idx = (idx << f["width"]) | ((word >> f["lsb"]) & ((1 << f["width"])-1))
            return (allow[idx//8] >> (idx%8))&1
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path)
    parser.add_argument("probes",type=Path,nargs="*")
    args = parser.parse_args()
    cells,rows = load_cells(args.folder)
    runs = {}
    for path in args.probes:
        tests = table(path)
        for t in tests:
            if t["status"] not in ["accepted","rejected"] or classify(int(t["word"],16),cells) != (t["status"] == "accepted"):
                raise ValueError((path,t))
        runs[path.name] = len(tests)
    native_yes = sum(int(r["accepted_words"]) for r in rows)
    source_outer = sum(int(r["raw_words"]) for r in rows)
    summary = {"encodings":2**32,"outer_patterns":len(rows),"matching_outer":source_outer,
        "outside_outer": 2**32-source_outer,"true":native_yes,"false":2**32-native_yes,
        "unresolved":0,"native_control_cells":sum(2**int(r["control_bits"]) for r in rows),
        "native_positive_control_cells":sum(int(r["accepted_controls"]) for r in rows),"checked_raw_tests":runs,
        "truth_sha256":hashlib.sha256((args.folder/"control_table.tsv").read_bytes()).hexdigest()}
    print(json.dumps(summary,indent=2))

if __name__ == "__main__":
    main()

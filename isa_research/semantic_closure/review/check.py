"""Independent, bounded probes of the pushed closure checker, encoding and XML graph."""
import argparse
import csv
import json
from pathlib import Path
import subprocess
import sys
import tarfile
from unittest.mock import patch
import xml.etree.ElementTree as ET

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE))
import dependencies
import verify


def check_ledger():
    command = [sys.executable, str(HERE / "verify.py")]
    result = subprocess.run(command, text=True, capture_output=True, check=False)
    if result.returncode != 2:
        raise ValueError(result.stdout + result.stderr)
    print("baseline exit 2:", result.stdout.strip())
    with (HERE / "obligations.csv").open() as fd:
        rows = list(csv.DictReader(fd))
    for name, change, expected in [
        ("omitted row", lambda r: r.pop(), "duplicate, omitted"),
        ("promoted row", lambda r: r[0].update(status="PROVED_REFINEMENT"), "no registered"),
        ("invented theorem name", lambda r: next(row for row in r if row["status"] == "IN_PROGRESS")
         .update(evidence="LCMClosure/Endpoint.lean#ThereIsNoSuchTheorem"), None),
    ]:
        mutated = [row.copy() for row in rows]
        change(mutated)
        # Replace only the one read of the CSV ledger, not the inventory reads
        # inside scope.make(). Both filesystem production inputs stay untouched.
        reader = csv.DictReader
        def read(file, *args, **kwargs):
            if getattr(file, "name", "") == str(HERE / "obligations.csv"):
                return iter(mutated)
            return reader(file, *args, **kwargs)
        try:
            with patch.object(verify.csv, "DictReader", read):
                checked = verify.check()
        except ValueError as err:
            if expected is None or expected not in str(err):
                raise
            print(f"{name}: rejected ({err})")
        else:
            if expected is not None or sum(checked.values()) != len(rows):
                raise ValueError(f"{name}: unexpected checker outcome")
            print(f"{name}: accepted as partial evidence ({len(rows)} unresolved rows)")


def check_fields():
    # Symbolic constructors are proved with the actual decoders in Controls.lean
    # for the Rn=30/31 controls. This count measures injectivity of the encoding
    # over its finite operand tuple domain, not semantic coverage of 2^32 words.
    yes, no = set(), set()
    for n in range(32):
        for m in range(32):
            for t in range(32):
                for scale in range(2):
                    w = 0xf8206800 | (m << 16) | (scale << 12) | (n << 5) | t
                    (no if n == 31 else yes).add(w)
    assert len(yes) == 63488 and len(no) == 2048 and yes.isdisjoint(no)
    print(f"UXTX raw words: {len(yes)} with Rn<31 and {len(no)} with Rn=31")


def check_graph(archive):
    graph = dependencies.build(archive)
    assert graph == json.loads((HERE / "source-dependencies.json").read_text())
    edges = [(section, key, target) for section, data in graph["reached"].items()
             for key, target in data["edges"].items()]
    assert all(len(target) == 1 for _, _, target in edges)
    print(f"published XML: {len(graph['roots'])} root sections, {len(graph['reached'])} reached, "
          f"{len(graph['files'])} files, {len(edges)} per-section labeled edges, "
          f"{len(graph['unresolved_links'])} unresolved")
    with tarfile.open(archive) as file:
        lib = next(m for m in file if m.name.endswith("/shared_pseudocode.xml"))
        xml = ET.fromstring(file.extractfile(lib).read())
    sections = list(xml.iter("ps"))
    for idx, evidence in [(203, "ProfilingSynchronizationBarrier();"),
                          (359, "return integer IMPLEMENTATION_DEFINED;")]:
        data = graph["reached"][f"shared_pseudocode.xml#{idx}.0"]
        assert not data["edges"] and evidence in "".join(sections[idx].find("pstext").itertext())
        print(f"zero-edge leaf {idx}: {data['name']} ({evidence})")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", type=Path)
    args = parser.parse_args()
    check_ledger()
    check_fields()
    check_graph(args.archive)

"""Challenge the real G3 row validator with independently chosen implementation and caller edits."""
import csv
import json
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[4]
pin = "275de306e7337a078f3d116bc2edc69baaabf118"
with tempfile.TemporaryDirectory() as tmp:
    tree = Path(tmp) / "tree"
    subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", root, tree], check=True)
    subprocess.run(["git", "-C", tree, "checkout", "-q", "--detach", pin], check=True)
    scope = tree / "isa_research/semantic_closure"
    sys.path.insert(0, str(scope))
    import rounding_row
    spec = json.loads((scope / "SCOPE.json").read_text())
    with (scope / "obligations.csv").open() as fh:
        row, = (r for r in csv.DictReader(fh) if r["id"] == rounding_row.KEY)
    rounding_row.validate(spec, row)
    for path, old, new in [
        ("isa_research/fp/FreshFP/Binary64.lean",
         "if op == .mul then return ← round (a.negative != b.negative) (a.sig*b.sig) 1 (a.exp+b.exp)",
         "if op == .mul then return (0,false)"),
        ("isa_research/fp_process/ScalarProcess/Machine.lean",
         "abbrev processSP : W := 0x701110", "abbrev processSP : W := 0x701111"),
    ]:
        file = tree / path
        src = file.read_text()
        assert src.count(old) == 1
        file.write_text(src.replace(old, new))
        try:
            rounding_row.validate(spec, row)
        except ValueError as err:
            assert "evidence changed" in str(err), str(err)
            print("Actual G3 validator rejected", path)
        else:
            raise AssertionError("row accepted mutation: " + path)
        file.write_text(src)
        rounding_row.validate(spec, row)
    bound = json.loads((scope / rounding_row.RECORD).read_text())["repository_sources"]
    print("Clean row accepted before and after both controls;", len(bound), "source files bound")

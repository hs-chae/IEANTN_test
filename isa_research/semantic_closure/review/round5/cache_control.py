"""Exercise G3's actual row validator with a changed task-owned implementation in an isolated checkout."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
PIN = "47da75f0b332083339edd36c9f752ad61e3e9c3f"
SCOPE = Path("isa_research/semantic_closure")
def run(args, **kwargs):
    return subprocess.run(args, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, **kwargs)
def checked(args, **kwargs):
    p = run(args, **kwargs)
    if p.returncode:
        raise SystemExit(p.stdout[-1500:])
    return p.stdout

with TemporaryDirectory() as tmp:
    tmp = Path(tmp)
    tree = tmp/"tree"
    checked(["git","clone","-q","--shared","--no-checkout",ROOT,tree])
    checked(["git","-C",tree,"checkout","-q","--detach",PIN])
    src = tree/"isa_research/fp"
    path = src/"FreshFP/Binary64.lean"
    original = path.read_text()
    line = "if op == .mul then return ← round (a.negative != b.negative) (a.sig*b.sig) 1 (a.exp+b.exp)"
    assert original.count(line) == 1
    path.write_text(original.replace(line,"if op == .mul then return (0,false)"))
    sys.path.insert(0,str(tree/SCOPE))
    import rounding_row
    import verify
    import csv
    spec = json.loads((tree/SCOPE/"SCOPE.json").read_text())
    with (tree/SCOPE/"obligations.csv").open() as ledger:
        row, = [r for r in csv.DictReader(ledger) if r["id"]==rounding_row.KEY]
    rounding_row.validate(spec,row)
    count = sum(verify.check().values())
    assert count == 1159
    print("changed source returns zero on every multiply; G3 validator still accepts, frozen ledger still 1159 open", flush=True)
    # The environment is the published positive replay's own cache and proof search path.
    audit = checked(["lean","-s","65536","OriginalClosure/RoundingAudit.lean"],cwd=tree/SCOPE)
    assert "SemanticFP.produced_word" in audit
    print("published RoundingAudit accepted with baseline FP object selection", flush=True)
    out = tmp/"wrong"
    (out/"FreshFP").mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(out)+":"+os.environ["LEAN_PATH"])
    checked(["lean","-R",src,"-o",out/"FreshFP/Binary64.olean",path],env=env)
    mutant = tmp/"Wrong.lean"
    mutant.write_text("import FreshFP.Binary64\nexample : FreshFP.Float64.operate .mul "
                      "0x3ff0000000000000 0x3ff0000000000000 = some (0,false) := by decide +kernel\n")
    checked(["lean",mutant],env=env)
    good = run(["lean",mutant])
    assert good.returncode and "false" in good.stdout
    print("kernel confirmed mutant 1*1 = +0; original rejected that equation", flush=True)

"""Run the four whole-cell validators, mutate each claim, and exercise the real final-tree gate."""
import csv
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

HERE = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(HERE))
import hint_row
import original_rows
import verify

with (HERE/"obligations.csv").open() as stream:
    rows = list(csv.DictReader(stream))
spec = json.loads((HERE/"SCOPE.json").read_text())
closed = {r["id"]:r for r in rows if r["status"] in verify.PROVED}
assert len(rows) == 1170 and len(closed) == 5 and sum(verify.check().values()) == 1165
assert closed.keys() == {"G0.identity",hint_row.KEY,*original_rows.KINDS}
for key in sorted(closed.keys()-{"G0.identity"}):
    validator = verify.VALIDATORS[key]
    validator(spec,closed[key])
    try:
        validator(spec,dict(closed[key],status="PROVED_EQUIVALENCE"))
    except ValueError:
        print("rejected stronger claim", key)
    else:
        raise AssertionError(key)
print("HINT",hint_row.partition(), "BR/BLR/reserved and RET",original_rows.register_partition())

def must_fail(action, exc):
    try:
        action()
    except exc:
        return
    raise AssertionError("false approval passed")

with TemporaryDirectory() as temp:
    root = Path(temp)
    scope = root/"isa_research/semantic_closure"
    (scope/"review").mkdir(parents=True)
    source = root/"isa_research/fresh/ISAIndependent/Semantics.lean"
    source.parent.mkdir(parents=True)
    source.write_text("def result := true\n")
    def git(*args):
        return subprocess.check_output(["git","-C",root,"-c","user.name=Fixture",
            "-c","user.email=fixture@localhost",*args],text=True).strip()
    def commit(message):
        git("add",".")
        git("commit","-qm",message)
    git("init","-q")
    commit("audited")
    pin = git("rev-parse","HEAD")
    record = dict(audited_source_commit=pin,reviewer="fixture",accepted_gates=list(verify.scope.GATES))
    receipt = scope/"review/final-approval.json"
    receipt.write_text(json.dumps(record))
    commit("sole addition is the review receipt")
    with patch.object(verify,"HERE",scope):
        verify.validate_final_review()
        (root/"untracked.lean").touch()
        must_fail(verify.validate_final_review,ValueError)
        (root/"untracked.lean").unlink()
        source.write_text("def result := false\n")
        must_fail(verify.validate_final_review,subprocess.CalledProcessError)
        commit("change external consumed module")
        must_fail(verify.validate_final_review,subprocess.CalledProcessError)
    print("G8 accepted a clean approval-only successor; rejected untracked, dirty and clean-committed external changes")

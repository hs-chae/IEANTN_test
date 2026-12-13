"""Focused evidence checks. All changes made by the controls stay in a temporary directory."""
import csv
import hashlib
import json
from pathlib import Path
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[4]
HINT = Path(sys.argv[1]).resolve()
FFT = Path(sys.argv[2]).resolve()
SCOPE = "isa_research/semantic_closure"
sys.path.insert(0, str(HINT/SCOPE))
import hint_row
import verify

def rev(repo):
    return subprocess.check_output(["git","-C",repo,"rev-parse","HEAD"],text=True).strip()

assert rev(HINT) == "fa9c6ff528f7b0bbfc5d43cd027f6c566deb4252"
assert rev(FFT) == "3b25e592be360ff981c600f4046f0647c4f745a3"
doc = json.loads((HINT/SCOPE/"SCOPE.json").read_text())
with (HINT/SCOPE/"obligations.csv").open() as file:
    row, = [r for r in csv.DictReader(file) if r["id"] == hint_row.KEY]
hint_row.validate(doc, row)
print("validated HINT partition", hint_row.partition())
try:
    hint_row.validate(doc, dict(row, status="PROVED_EQUIVALENCE"))
except ValueError:
    print("HINT support-to-equivalence mutation rejected")
else:
    raise AssertionError("HINT claim accepted wrong strength")

raw = (FFT/"isa_research/fp/inputs/fftw-strict.elf").read_bytes()
assert raw[:6] == b"\x7fELF\x02\x01"
phoff, = struct.unpack_from("<Q",raw,32)
size, count = struct.unpack_from("<HH",raw,54)
words = {}
for i in range(count):
    kind,flags,pos,addr,_,life,_,_ = struct.unpack_from("<IIQQQQQQ",raw,phoff+i*size)
    if kind == 1 and flags & 1:
        for pc in range(0x210c0c, 0x210c20, 4):
            if addr <= pc and pc+4 <= addr+life:
                words[pc], = struct.unpack_from("<I",raw,pos+pc-addr)
assert list(words.values()) == [0x9240f908,0xeb15011f,0xad028fe2,0xad0387e4,0x5400006d]
print("ELF",hashlib.sha256(raw).hexdigest(),[(hex(k),hex(v)) for k,v in words.items()])

with TemporaryDirectory() as temp:
    # Exercise the actual final-approval function on a toy clean git history
    # with the real directory layout. The worktrees and their receipts stay untouched.
    root = Path(temp)
    scope = root/SCOPE
    (scope/"review").mkdir(parents=True)
    upstream = root/"isa_research/fresh/ISAIndependent/Semantics.lean"
    upstream.parent.mkdir(parents=True)
    upstream.write_text("def result := true\n")
    def git(*args):
        subprocess.run(["git","-C",root,*args],check=True,capture_output=True)
    git("init","-q")
    git("add",".")
    git("-c","user.name=Fixture","-c","user.email=fixture@localhost",
        "commit","-qm","reviewed")
    pin = rev(root)
    record = dict(audited_source_commit=pin, reviewer="fixture",
                  accepted_gates=list(verify.scope.GATES))
    (scope/"review/final-approval.json").write_text(json.dumps(record))
    upstream.write_text("def result := false\n")
    git("add",".")
    git("-c","user.name=Fixture","-c","user.email=fixture@localhost",
        "commit","-qm","change consumed source outside closure directory")
    with patch.object(verify, "HERE", scope):
        verify.validate_final_review()
    print("final-review scope control: accepted a changed external source on its clean successor")

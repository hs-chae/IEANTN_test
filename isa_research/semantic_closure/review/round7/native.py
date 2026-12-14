"""Replay closed original conclusions and challenge a changed, well-typed source register."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
bridge = here.parents[1] / "hol_bridge"
sys.path.insert(0, str(bridge))
import replay

sb, hol = (Path(v).resolve() for v in sys.argv[1:])
for repo, key in ((sb, "sb"), (hol, "hol")):
    replay.check_revision(repo, replay.PINS[key])
with TemporaryDirectory() as work:
    tmp = Path(work)
    deps = bridge.parents[1] / "hol"
    cbv = tmp / "cbv.ml"
    subprocess.run([sys.executable, deps / "prepare_gate.py", sb, cbv], check=True)
    original = bridge / "PhysicalTokens.lean"
    lines = original.read_text().splitlines()
    ms, = (i for i, line in enumerate(lines) if line.startswith("def msubTokens"))
    reg = '"C","WORD5","N","13"'
    assert lines[ms].count(reg) >= 1
    lines[ms] = lines[ms].replace(reg, '"C","WORD5","N","12"', 1)
    mutant = tmp / "wrong-register.lean"
    mutant.write_text("\n".join(lines) + "\n")
    files = ["arm/proofs/base.ml", cbv, *(deps / f for f in
        ("gate.ml", "families.ml", "add_immediate.ml", "raw_branches.ml")),
        *(bridge / f for f in replay.HOL_FILES[:replay.HOL_FILES.index("PhysicalFormula.ml")+1])]
    code = ";\n".join("loadt " + json.dumps(str(f)) for f in files)
    script = f"""use_file_raise_failure := true;;
verbose := false;;
let () = try {code} with e -> prerr_endline(Printexc.to_string e); exit 1;;
let () = try
  let actual = closure_physical_check {json.dumps(str(original))} in
  if List.length actual <> 3 || List.exists (fun th -> hyp th <> []) actual then failwith "open";
  let rejected = try ignore(closure_physical_check {json.dumps(str(mutant))});false
      with Failure _ -> true in
  if not rejected then failwith "changed register accepted";
  print_endline "ROUND7_PHYSICAL_OK"
  with e -> prerr_endline(Printexc.to_string e); exit 1;;
exit 0;;
"""
    p = subprocess.run([hol / "hol.sh"], input=script, text=True, cwd=sb,
                       env=dict(os.environ, LINE_EDITOR="env"), stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode or not re.search(r"(?m)^#?\s*ROUND7_PHYSICAL_OK\s*$", p.stdout):
        raise SystemExit(p.stdout[-2000:])
    print("Original HOL kernel accepted three closed physical propositions, rejected the first MSUB register X13 changed to X12.")

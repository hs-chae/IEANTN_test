"""Run the published native HOL dependency chain and the original exact-length RET witness."""
import json
import os
import re
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
BRIDGE = HERE.parents[1]/"hol_bridge"
sys.path.insert(0, str(BRIDGE))
import replay

sb, hol = (Path(arg).resolve() for arg in sys.argv[1:])
for path, pin in ((sb, "sb"), (hol, "hol")):
    replay.check_revision(path, replay.PINS[pin])
with TemporaryDirectory() as directory:
    tmp = Path(directory)
    deps = BRIDGE.parents[1]/"hol"
    cbv = tmp/"cbv.ml"
    subprocess.run([sys.executable, deps/"prepare_gate.py", sb, cbv], check=True)
    files = ["arm/proofs/base.ml", cbv, *(deps/f for f in
        ("gate.ml", "families.ml", "add_immediate.ml", "raw_branches.ml")),
        *(BRIDGE/f for f in ["Native.ml","Cell.ml","Bus.ml","Coordinates.ml","Hints.ml","HintDomain.ml","Branches.ml","RegisterBranches.ml","BitPorts.ml","StatePorts.ml"]), "common/relational_n.ml", HERE/"Native.ml"]
    loader = ";\n".join("loadt "+json.dumps(str(f)) for f in files)
    driver = f"""use_file_raise_failure := true;;
verbose := false;;
let () = try {loader}
with exn -> prerr_endline (Printexc.to_string exn); exit 1;;
let () = if List.exists (fun t -> hyp t <> []) [ROUND4_RET_ENTRY;ROUND4_RET_STEP;ROUND4_RET_ALL] then exit 1
else print_endline "ROUND4_NATIVE_CHECKED";;
exit 0;;
"""
    p = subprocess.run([hol/"hol.sh"], input=driver, cwd=sb, text=True,
        env=dict(os.environ, LINE_EDITOR="env"), stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or not re.search(r"(?m)^#?[ \t]*ROUND4_NATIVE_CHECKED[ \t]*$", p.stdout):
        raise SystemExit(p.stdout[-3500:])
    print("HOL closed ROUND4_RET_ENTRY, ROUND4_RET_STEP and ROUND4_RET_ALL for any native step count and initial history")

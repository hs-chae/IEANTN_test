"""Rebuild the two raw branch traces in the original HOL kernel; check the other candidate leaves."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[3]
HOL = REPO/"isa_research/hol"
PINS = {"branches":"b7107d6cd78153c90cf61dc290c23761b9bd87ff",
        "hint":"fa9c6ff528f7b0bbfc5d43cd027f6c566deb4252",
        "fft":"3b25e592be360ff981c600f4046f0647c4f745a3"}
sb, hol = (Path(arg).resolve() for arg in sys.argv[1:])
for path, expected in [(sb,"aa59eba476b9f08fd1f09b6db5ede656f2f48eb0"),
                       (hol,"a4e3638841f84c246c7fd58f092f1f2734a0514d")]:
    assert subprocess.check_output(["git","-C",path,"rev-parse","HEAD"],text=True).strip() == expected
    subprocess.run(["git","-C",path,"diff","--quiet","HEAD"],check=True)

with TemporaryDirectory() as temp:
    tmp = Path(temp)
    cbv = tmp/"cbv.ml"
    subprocess.run(["python3",HOL/"prepare_gate.py",sb,cbv],check=True)
    parts = [cbv, *(HOL/f for f in ["gate.ml","families.ml","add_immediate.ml","raw_branches.ml"])]
    for target, file in [("branches","hol_bridge/Branches.ml"),("hint","hol_bridge/HintDomain.ml"),
                         ("hint","OriginalClosure/HintOutside.ml"),("hint","OriginalClosure/Logical.ml"),
                         ("fft","OriginalClosure/FFTMask.ml")]:
        copied = tmp/Path(file).name
        copied.write_bytes(subprocess.check_output(["git","-C",REPO,"show",
            f"{PINS[target]}:isa_research/semantic_closure/{file}"]))
        parts.append(copied)
    parts.append(HERE/"BranchLoss.ml")
    check = tmp/"check.ml"
    check.write_text("""
let roots = [REVIEW_B_SAME; REVIEW_B_NEXT; REVIEW_B_EVENT_SEPARATION; REVIEW_ALL_B;
             REVIEW_B_TARGET_INJECTIVE; CLOSURE_HINT_OUTSIDE_ALL; LOGICAL_MASK_POSITION;
             FFT_MASK_STEP; FFT_MASK_FINITE];;
if List.length LOGICAL_RAW_ALIASES <> 16 then failwith "missing aliases";;
List.iter (fun th -> if hyp th <> [] then failwith "open theorem") (roots @ LOGICAL_RAW_ALIASES);;
print_endline "ROUND2_HOL_DONE";;
""")
    parts.append(check)
    driver = ("use_file_raise_failure := true;;\nverbose := false;;\nlet () = try\n"
              + ";\n".join("loadt "+json.dumps(str(f)) for f in ["arm/proofs/base.ml",*parts])
              + "\nwith exn -> prerr_endline (Printexc.to_string exn); exit 1;;\nexit 0;;\n")
    result = subprocess.run([hol/"hol.sh"],input=driver,text=True,cwd=sb,
        env=dict(os.environ,LINE_EDITOR="env"),stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode or "\nROUND2_HOL_DONE\n" not in result.stdout:
        raise SystemExit(result.stdout[-2500:])
    print("HOL checked 5 closed review theorems, native HINT complement, 16 logical aliases, "
          "bit-position formula, fetched FFT AND and finite threshold")

"""Replay the original HOL Light model against site and cross-model raw words."""
import argparse
import csv
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

from census import S2N, source_index

HERE = Path(__file__).resolve().parent
HOLLIGHT = "a4e3638841f84c246c7fd58f092f1f2734a0514d"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("s2n", type=Path)
parser.add_argument("hol", type=Path, help="The pinned, built HOL Light checkout")
parser.add_argument("probes", type=Path, help="TSV with eight-digit raw word in its first column")
parser.add_argument("output", type=Path, help="Directory for the replay and its HOL log")
parser.add_argument("--logical", type=Path, help="Supplementary 16,384-row logical-immediate matrix")
parser.add_argument("--fp-words", type=Path, help="TSV of actual FP-image raw words")
parser.add_argument("--folded-elf", type=Path, help="Prove all three nu-folded.elf producer steps at its linked address")
parser.add_argument("--strict-nu-elf", type=Path, help="Prove the strict nu producer reaches a native decode dead end")
parser.add_argument("--scalar-elf", type=Path, help="Prove the scalar FFTW producer reaches the first unsupported fetch in 177 steps")
args = parser.parse_args()
if args.folded_elf:
    expected = "f3dd10da9f2b35ac397c054154f26f8cb94a9f35a2c730c671250ee330059330"
    if hashlib.sha256(args.folded_elf.read_bytes()).hexdigest() != expected:
        raise SystemExit("Unexpected nu-folded.elf hash")
if args.strict_nu_elf:
    expected = "407f71671ee3f170378d5a005dddb1e22020f19024960a9d71332104700090f9"
    if hashlib.sha256(args.strict_nu_elf.read_bytes()).hexdigest() != expected:
        raise SystemExit("Unexpected nu-fenv-strict.elf hash")
if args.scalar_elf:
    expected = "32ac33f10d6eb1017f633b911970224337fe1994146f5134237d8269b8aea9a1"
    if hashlib.sha256(args.scalar_elf.read_bytes()).hexdigest() != expected:
        raise SystemExit("Unexpected fftw-scalar.elf hash")
s2n, hol, probes, out = (v.resolve() for v in (args.s2n,args.hol,args.probes,args.output))
if not probes.is_file():
    raise SystemExit("No input TSV")
if subprocess.check_output(["git","-C",hol,"rev-parse","HEAD"],text=True).strip() != HOLLIGHT:
    raise SystemExit("Wrong HOL Light revision")
source_index(s2n)
out.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory() as tmp:
    cbv = Path(tmp)/"cbv.ml"
    subprocess.run([sys.executable,HERE/"prepare_gate.py",s2n,cbv],check=True)
    def mlpath(path):
        return json.dumps(str(path))
    logical_load = f"loadt {mlpath(HERE/'logical.ml')};" if args.logical else ""
    logical_run = (f"isa_logical {mlpath(args.logical.resolve())} {mlpath(out/'logical.tsv')} {mlpath(out/'logical_facts.tsv')};"
                   if args.logical else "")
    fp_run = (f"isa_probe {mlpath(args.fp_words.resolve())} {mlpath(out/'fp_probes.tsv')};"
              if args.fp_words else "")
    folded_run = (f"isa_folded_producer {mlpath(args.folded_elf.resolve())} {mlpath(out/'fp_folded.tsv')};"
                  if args.folded_elf else "")
    strict_nu_run = (f"isa_strict_nu_prefix {mlpath(args.strict_nu_elf.resolve())} {mlpath(out/'fp_strict_nu.tsv')};"
                     if args.strict_nu_elf else "")
    scalar_load = f"loadt {mlpath(HERE/'scalar_prefix.ml')};" if args.scalar_elf else ""
    scalar_run = (f"isa_scalar_prefix {mlpath(args.scalar_elf.resolve())} {mlpath(out/'fp_scalar.tsv')} "
                  f"{mlpath(out/'fp_scalar_path.tsv')};" if args.scalar_elf else "")
    driver = f"""
use_file_raise_failure := true;;
verbose := false;;
let () = try
  loadt "arm/proofs/base.ml";
  loadt {mlpath(cbv)};
  loadt {mlpath(HERE/"gate.ml")};
  loadt {mlpath(HERE/"families.ml")};
  loadt {mlpath(HERE/"fp_folded.ml")};
  {scalar_load}
  loadt {mlpath(HERE/"observations.ml")};
  loadt {mlpath(HERE/"broad_steps.ml")};
  loadt {mlpath(HERE/"windows.ml")};
  loadt {mlpath(HERE/"prefix.ml")};
  {logical_load}
  loadt {mlpath(HERE/"add_immediate.ml")};
  loadt {mlpath(HERE/"raw_branches.ml")};
  loadt {mlpath(HERE/"domain.ml")};
  loadt {mlpath(HERE/"overlap.ml")}
with exn -> prerr_endline (Printexc.to_string exn); exit 1;;
let () = try
  isa_probe {mlpath(probes)} {mlpath(out/"probes.tsv")};
  isa_probe {mlpath(HERE/"supplement.tsv")} {mlpath(out/"supplement_results.tsv")};
  {fp_run}
  {folded_run}
  {strict_nu_run}
  {scalar_run}
  isa_families {mlpath(out/"families.tsv")};
  isa_workload {mlpath(HERE/"sites.tsv")} {mlpath(out/"observations.tsv")} {mlpath(out/"symbolic.tsv")};
  isa_all_add_imm {mlpath(out/"add_immediate.tsv")};
  isa_prefix_result {mlpath(HERE.parents[1]/"binary_lcm/image/primecover.elf")} {mlpath(out/"prefix.tsv")};
  {logical_run}
  isa_raw_branches {mlpath(out/"raw_branches.tsv")};
  isa_domain_count {mlpath(out/"domain.tsv")} {mlpath(out/"domain_facts.tsv")};
  isa_broad_steps {mlpath(out/"probes.tsv")} {mlpath(out/"broad_pre.tsv")} [0;1];
  isa_repair_overlaps {mlpath(out/"broad_pre.tsv")} {mlpath(out/"broad_steps.tsv")};
  isa_complete_windows {mlpath(out/"broad_steps.tsv")} {mlpath(out/"window_proofs.tsv")};
  print_endline "ISA_REPLAY_DONE"
with exn -> prerr_endline (Printexc.to_string exn); exit 1;;
exit 0;;
"""
    env = dict(os.environ, LINE_EDITOR="env")
    with (out/"replay.log").open("w") as log:
        subprocess.run([hol/"hol.sh"], cwd=s2n, input=driver, text=True,
                       stdout=log,stderr=subprocess.STDOUT,check=True,env=env)
    if "ISA_REPLAY_DONE" not in (out/"replay.log").read_text():
        raise SystemExit("Missing completion marker")
def rows(p):
    with p.open() as f:
        return list(csv.DictReader(f,delimiter="\t"))
native, inputs, workload = rows(out/"probes.tsv"), rows(probes), rows(out/"observations.tsv")
if [r["word"] for r in native] != [r["word"] for r in inputs]:
    raise SystemExit("Native output and input word sequences differ")
if len(workload) != 82 or any(r["outcome"] == "unresolved" for r in workload):
    raise SystemExit("Missing workload observation(s)")
if len(rows(out/"broad_steps.tsv")) != 2 * sum(r["status"] == "accepted" for r in native):
    raise SystemExit("Missing broad execution row(s)")
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
subprocess.run([sys.executable,HERE/"memory_windows.py",out/"broad_steps.tsv",out/"memory_windows.tsv"],check=True)
windows = {(r["word"],r["seed"]):r["probe_bytes64_decimal"] for r in rows(out/"memory_windows.tsv")
           if r["normalization"] == "parsed kernel update"}
checked_windows = {(r["word"],r["seed"]):r["probe_bytes64_decimal"] for r in rows(out/"window_proofs.tsv")}
if windows != checked_windows:
    raise SystemExit("Memory window numeral differs from the original HOL projection")
with (out/"domain_summary.json").open("w") as summary:
    raw = [out/"probes.tsv",out/"supplement_results.tsv"] + ([out/"logical.tsv"] if args.logical else [])
    subprocess.run([sys.executable,HERE/"domain_check.py",out,*raw],stdout=summary,check=True)
result_names = ["domain.tsv","domain_facts.tsv","control_table.tsv","raw_branches.tsv",
                "memory_windows.tsv","window_proofs.tsv","domain_summary.json","probes.tsv","families.tsv","observations.tsv","symbolic.tsv","broad_steps.tsv",
                "prefix.tsv","add_immediate.tsv","supplement_results.tsv"]
if args.logical:
    logical, matrix = rows(out/"logical.tsv"), rows(args.logical)
    if [r["word"] for r in logical] != [r["word"] for r in matrix]:
        raise SystemExit("Incomplete logical-immediate matrix")
    result_names.extend(["logical.tsv","logical_facts.tsv","rotated_fields.tsv"])
fp_inputs = {}
if args.fp_words:
    fp, matrix = rows(out/"fp_probes.tsv"), rows(args.fp_words)
    if [r["word"] for r in fp] != [r["word"] for r in matrix]:
        raise SystemExit("Incomplete FP-image word matrix")
    fp_inputs = {"fp_words": len(matrix), "fp_input_sha256": digest(args.fp_words)}
    result_names.append("fp_probes.tsv")
if args.folded_elf:
    result_names.append("fp_folded.tsv")
if args.strict_nu_elf:
    result_names.append("fp_strict_nu.tsv")
if args.scalar_elf:
    result_names.extend(["fp_scalar.tsv","fp_scalar_path.tsv"])
print(json.dumps({**fp_inputs,"s2n":S2N,"hol":HOLLIGHT,"inputs":len(inputs),"input_sha256":digest(probes),
    "results":{p.name:digest(p) for p in [out/n for n in
        result_names]}},indent=2))

"""Kernel-check the folded FFTW producer using pinned HOL Light and s2n-bignum."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from generate import check_rendered

HERE = Path(__file__).resolve().parent
INPUT = HERE.parent / "fp" / "inputs"
S2N = "aa59eba476b9f08fd1f09b6db5ede656f2f48eb0"
HOL = "a4e3638841f84c246c7fd58f092f1f2734a0514d"
ELF = "91545fcab63699326eac336d0438198d7f77aa4957b12faceb0dd9e7acd3aa5d"
REFERENCE = "6e3fb5a7b4519386f02d2f058606cb55db58d30c16949bded025416d4efa49ca"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_source(path, revision):
    actual = subprocess.check_output(["git", "-C", path, "rev-parse", "HEAD"], text=True).strip()
    if actual != revision:
        raise SystemExit(f"Unexpected revision {actual} at {path}")
    subprocess.run(["git", "-C", path, "diff", "--quiet", "HEAD", "--", "."], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s2n", type=Path)
    parser.add_argument("hol", type=Path)
    parser.add_argument("output", type=Path, help="Destination directory for the HOL log and JSON receipt")
    args = parser.parse_args()
    s2n, hol, out = (p.resolve() for p in (args.s2n, args.hol, args.output))
    check_source(s2n, S2N)
    check_source(hol, HOL)
    if digest(INPUT / "fftw-output.elf") != ELF or digest(INPUT / "fftw-fixed-native.txt") != REFERENCE:
        raise SystemExit("Input ELF or numerical reference digest changed")
    check_rendered()
    modules = ["images", "fft_goal", "fft_data", "public_goal", "halves", "proof", "final", "witness"]
    loads = "".join(f'loadt {json.dumps(str(HERE / (name + ".ml")))};\n' for name in modules)
    command = 'use_file_raise_failure := true;;\nverbose := false;;\n'
    command += 'let () = try loadt "arm/proofs/base.ml";\n' + loads
    command += '''() with ex -> prerr_endline (Printexc.to_string ex); exit 1;;
let () = try let audited = ["return",FFTW_FOLDED_ORIGINAL_26;"entry",FFTW_FOLDED_ORIGINAL_ENTRY] in
  List.iter (fun (name,th) -> if hyp th <> [] then failwith ("open theorem: "^name);
    print_endline ("FP_THEOREM_"^name); print_endline (string_of_term (concl th))) audited;
  print_endline "FP_ORIGINAL_FFTW_KERNEL_PASS"
  with ex -> prerr_endline (Printexc.to_string ex); exit 1;;
exit 0;;
'''
    out.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    log = out / "hol.log"
    with log.open("w") as f:
        p = subprocess.run([hol / "hol.sh"], cwd=s2n, input=command, text=True,
                           stdout=f, stderr=subprocess.STDOUT, env={**os.environ, "LINE_EDITOR": "env"})
    markers = [line.strip() for line in log.read_text().splitlines()]
    if p.returncode or "FP_ORIGINAL_FFTW_KERNEL_PASS" not in markers:
        raise SystemExit(f"HOL replay failed. See {log}")
    receipt = dict(s2n=S2N, hol=HOL, fftw_elf_sha256=ELF, reference_sha256=REFERENCE,
                   module_sha256={m: digest(HERE / (m + ".ml")) for m in modules},
                   elapsed_seconds=round(time.monotonic() - started, 2),
                   instructions=26, output_words=17, output_bytes=136,
                   public_theorems=["FFTW_FOLDED_ORIGINAL_26", "FFTW_FOLDED_ORIGINAL_ENTRY"],
                   open_hypotheses=0, validation="FP_ORIGINAL_FFTW_KERNEL_PASS")
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt))


if __name__ == "__main__":
    main()

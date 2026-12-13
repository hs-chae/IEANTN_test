"""Replay just the audited native HOL definitions, universal guard and token binding."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
BRIDGE = HERE.parent / "hol_bridge"
EXPECTED = {"s2n": "aa59eba476b9f08fd1f09b6db5ede656f2f48eb0",
            "hol": "a4e3638841f84c246c7fd58f092f1f2734a0514d"}


def main():
    cli = argparse.ArgumentParser()
    for key in EXPECTED:
        cli.add_argument(key, type=Path)
    args = cli.parse_args()
    for key, pin in EXPECTED.items():
        path = getattr(args, key)
        head = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"],
                                       text=True).strip()
        if head != pin:
            raise ValueError(f"wrong {key} revision")
        subprocess.run(["git", "-C", str(path), "diff", "--quiet", "HEAD"], check=True)
    name = lambda path: json.dumps(str(path))
    # HOL Light reads each toplevel phrase separately. Put the verification
    # callback in a freshly loaded file, after Native.ml defines its constants.
    with tempfile.TemporaryDirectory() as temp:
        checks = Path(temp) / "checks.ml"
        checks.write_text(
            f"let ths = closure_check_lean_tokens {name(BRIDGE/'Tokens.lean')};;\n"
            f"let certs = closure_check {name(BRIDGE/'terms.cert')};;\n"
            "if List.length ths <> 3 || List.length certs <> 3 then failwith \"count\";;\n"
            "if hyp REVIEW_UNALIGNED_PC <> [] then failwith \"open theorem\";;\n"
            "print_endline \"SEMANTIC_REVIEW_NATIVE_DONE\";;\n")
        files = ["arm/proofs/base.ml", BRIDGE/"Cell.ml", BRIDGE/"Native.ml",
                 BRIDGE/"Export.ml", HERE/"Native.ml", checks]
        driver = ("use_file_raise_failure := true;;\nverbose := false;;\nlet () = try\n  "
                  + ";\n  ".join(f"loadt {name(f)}" for f in files)
                  + "\nwith exn -> prerr_endline (Printexc.to_string exn); exit 1;;\nexit 0;;\n")
        log = Path(temp)/"replay.log"
        with log.open("w") as out:
            proc = subprocess.run([args.hol.resolve()/"hol.sh"], cwd=args.s2n, input=driver,
                                  env=dict(os.environ, LINE_EDITOR="env"), text=True,
                                  stdout=out, stderr=subprocess.STDOUT)
        tail = log.read_text()
        if proc.returncode or "\nSEMANTIC_REVIEW_NATIVE_DONE\n" not in tail:
            raise SystemExit(tail[-5000:])
    print("HOL Light independently checked original arm_STR misaligned-SP arbitrary-PC successors "
          "and three exact term/token bindings")


if __name__ == "__main__":
    main()

"""Verify that four false observations fail in the actual loaded original-model checker."""

import argparse
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).parent
FACTS = [
    ("opcode", "duplicateLoadRejected", "0xa9407c1f", "0xa940041f"),
    ("carry", "carryInputOrder", "some false", "some true"),
    ("width", "wordClearsHighHalf", "0xfffffffe ∧", "0xfffffffffffffffe ∧"),
    ("memory", "storePermissions", "some 12 ∧", "some 13 ∧"),
]


def main(out):
    out.mkdir(parents=True, exist_ok=True)
    source = (HERE / "Controls.lean").read_text()
    for case, theorem, old, new in FACTS:
        before, body = source.split("theorem " + theorem, 1)
        assert old in body.split("theorem ", 1)[0]
        mutated = before + "theorem " + theorem + body.replace(old, new, 1)
        file = out / (case + ".lean")
        file.write_text(mutated)
        proc = subprocess.run(
            ["lean", "-s", "65536", file],
            capture_output=True,
            text=True,
            env=os.environ,
        )
        evidence = proc.stdout + proc.stderr
        (out / (case + ".log")).write_text(evidence)
        if proc.returncode != 1 or "decide" not in evidence or "false" not in evidence:
            raise ValueError((case, proc.returncode, evidence[-400:]))
        print(case, "mutant rejected by kernel decision", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("out", type=Path)
    main(p.parse_args().out)

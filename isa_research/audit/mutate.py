"""Compile genuine semantic mutations and require rejection by raw fetched-step regression theorems."""

from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
changes = [
    ("control", None, None),
    ("borrow", "decide (y ≤ x)", "decide (y < x)"),
    ("store-byte", "then byteAt val offset else", "then byteAt val (offset+1) else"),
    (
        "zero-divisor",
        "if x m == 0 then 0 else x n / x m",
        "if x m == 0 then 1 else x n / x m",
    ),
]
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
for name, old, new in changes:
    d = out / name
    shutil.copytree(
        HERE.parent / "fresh", d, ignore=shutil.ignore_patterns(".lake", "__pycache__")
    )
    s = d / "ISAIndependent/Semantics.lean"
    if old:
        t = s.read_text()
        if t.count(old) != 1:
            raise ValueError("unmatched mutation")
        s.write_text(t.replace(old, new))
    with (d / "compile.log").open("w") as log:
        built = subprocess.run(
            ["lake", "build", "ISAIndependent.Checked"],
            cwd=d,
            stdout=log,
            stderr=subprocess.STDOUT,
            check=False,
        )
    if built.returncode:
        compile_log = (d / "compile.log").read_text()
        if (
            name == "store-byte"
            and "ISAIndependent/Lemmas.lean" in compile_log
            and "val.toBitVec" in compile_log
        ):
            print(
                name,
                "mutated store rejected by existing universal read64_write64 theorem",
                flush=True,
            )
            continue
        raise ValueError((name, compile_log[-800:]))
    res = subprocess.run(
        ["lake", "env", "lean", HERE / "StepControls.lean"],
        cwd=d,
        capture_output=True,
        text=True,
    )
    msg = res.stdout + res.stderr
    (d / "gate.log").write_text(msg)
    if (old is None and res.returncode != 0) or (
        old and not (res.returncode == 1 and "decide" in msg and "false" in msg)
    ):
        raise ValueError((name, res.returncode, msg[-1000:]))
    print(
        name,
        "kernel control passed"
        if not old
        else "mutated fetch/execute behavior rejected",
        flush=True,
    )

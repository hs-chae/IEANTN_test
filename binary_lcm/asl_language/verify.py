#!/usr/bin/env python3
"""Clean replay of PrimeCover, Arm correspondence, the language bridge and executable comparisons."""

import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from datetime import datetime, timezone
import gzip
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

HERE = Path(__file__).resolve().parent
LCM = HERE.parent
ROOT = LCM.parent
PY = sys.executable
IMPORT = re.compile(r"^import ASLLang\.(\w+)$", re.M)


def run(a):
    start = time.monotonic()
    env = dict(
        os.environ,
        ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip(),
        PYTHONDONTWRITEBYTECODE="1",
    )
    tmp = LCM / ".build/language-replays"
    tmp.mkdir(parents=True, exist_ok=True)
    out = a.out.resolve() if a.out else Path(tempfile.mkdtemp(dir=tmp))
    out.mkdir(parents=True, exist_ok=True)
    entries = {p.name for p in out.iterdir()}
    permitted = {"baseline"} if a.continue_after_baseline else set()
    if entries != permitted:
        raise ValueError(f"unexpected replay output contents in {out}: {entries}")

    logs = out / "logs"
    logs.mkdir()
    gen = out / "ASLLang"
    gen.mkdir()
    stages = {}

    def checked(name, args, cwd=ROOT):
        t = time.monotonic()
        log = logs / (name + ".log")
        with log.open("w") as fp:
            p = subprocess.run(
                [str(x) for x in args],
                cwd=cwd,
                env=env,
                stdout=fp,
                stderr=subprocess.STDOUT,
            )
        if p.returncode:
            raise RuntimeError(
                f"{name} failed: {log}\n"
                + "\n".join(log.read_text().splitlines()[-22:])
            )
        stages[name] = round(time.monotonic() - t, 3)
        print(f"{name} {stages[name]}s", flush=True)

    old = out / "baseline"
    cmd = [PY, LCM / "asl/verify.py", "--jobs", a.jobs, "--out", old]
    if a.archive:
        cmd += ["--archive", a.archive.resolve()]
    if a.continue_after_baseline:
        prior = json.loads((old / "replay.json").read_text())
        if (
            not prior["baseline_rebuilt"]
            or "kernel-mutations" not in prior["stage_seconds"]
        ):
            raise ValueError(
                "predecessor replay must include the original LCM build and the mutations"
            )
        # The predecessor was rebuilt in this checkout during this run. Allow
        # advancing only the newly added language area between the two stages.
        checked(
            "predecessor-source-identity",
            [
                "git",
                "diff",
                "--exit-code",
                prior["revision"],
                "--",
                ".",
                ":(exclude)binary_lcm/asl_language/**",
            ],
        )
        stages["baseline"] = prior["elapsed_seconds"]
    else:
        checked("baseline", cmd)

    base = LCM / ".build"
    packages = Path(env.get("LCM_PACKAGE_DIR", ROOT / ".lake/packages")).resolve()
    upstream = Path(env.get("UPSTREAM_DIR", base / "isa/code-verification")).resolve()
    search = [
        out,
        old / "source",
        base / "joined",
        base / "isa/lean",
        LCM / "math/.build",
        LCM / "machine/.build",
        upstream / "arm64-semantics/Arm64/.lake/build/lib/lean",
    ]
    search.extend(
        packages / p["name"] / ".lake/build/lib/lean"
        for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
    )
    env["LEAN_PATH"] = os.pathsep.join(map(str, search))
    herd = env.get("LCM_HERDTOOLS_SOURCE")
    legacy = env.get("LCM_ASLI_SOURCE")
    if not (herd and legacy):
        toolcache = Path(a.tool_cache or base / "language-tools").resolve()
        checked(
            "external-tool-build",
            [PY, HERE / "validation/bootstrap.py", toolcache, "--jobs", a.jobs],
        )
        herd = str(toolcache / "herdtools7")
        legacy = str(toolcache / "asl-interpreter-arm")
        env.update(
            LCM_HERDTOOLS_SOURCE=herd,
            LCM_ASLI_SOURCE=legacy,
            LCM_ASLI_Z3LIB=str(toolcache / "opam-root/lang/lib/z3"),
        )
    checked(
        "control-inputs",
        [
            PY,
            HERE / "prepare_control.py",
            "--herd",
            herd,
            "--out",
            gen / "ControlInputs.lean",
        ],
    )
    checked(
        "record-inputs",
        [
            PY,
            HERE / "prepare_fields.py",
            "--herd",
            herd,
            "--out",
            gen / "FieldInputs.lean",
        ],
    )
    checked(
        "arithmetic-inputs",
        [
            PY,
            HERE / "prepare_arithmetic.py",
            "--herd",
            herd,
            "--legacy",
            legacy,
            "--out",
            gen / "ArithmeticInputs.lean",
        ],
    )
    src = {p.stem: p for d in (HERE / "ASLLang", gen) for p in d.glob("*.lean")}
    deps = {k: set(IMPORT.findall(p.read_text())) for k, p in src.items()}
    for k, d in deps.items():
        if d - src.keys():
            raise ValueError(f"missing imports in {k}: {d - src.keys()}")

    def compile_one(k):
        p = src[k]
        checked(
            k,
            [
                "lean",
                "-j",
                "2",
                "-s",
                "65536",
                "-o",
                gen / (k + ".olean"),
                Path("ASLLang") / p.name,
            ],
            p.parent.parent,
        )

    done = set()
    sent = set()
    pending = {}
    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        while len(done) < len(src):
            for name in sorted(src.keys() - sent):
                if len(pending) >= a.jobs:
                    break
                if deps[name] <= done:
                    pending[pool.submit(compile_one, name)] = name
                    sent.add(name)
            if not pending:
                raise RuntimeError(f"cyclic dependencies: {src.keys() - done}")
            for future in wait(pending, return_when=FIRST_COMPLETED)[0]:
                future.result()
                done.add(pending.pop(future))
    checked(
        "baseline-body-graph",
        ["lean", "-s", "65536", HERE / "review/BaselineBodies.lean"],
    )
    release = "66820445b78246a5c3672c798b8297dd612d1687"
    if subprocess.run(
        ["git", "-C", herd, "cat-file", "-e", release + "^{commit}"],
        stderr=subprocess.DEVNULL,
    ).returncode:
        checked(
            "release-source",
            [
                "git",
                "-C",
                herd,
                "fetch",
                "--depth=1",
                "https://github.com/herd/herdtools7.git",
                release,
            ],
        )
    checked(
        "versions",
        [PY, HERE / "review/compare_versions.py", herd, "--out", out / "versions.csv"],
    )
    checked(
        "independent-execution",
        [
            PY,
            HERE / "validation/verify.py",
            "--xml",
            old / "source/xml",
            "--out",
            out / "independent",
        ],
    )
    reference_tool = Path(herd) / "asllib/_build/default/aslref.exe"
    if env.get("LCM_ASLI_Z3LIB"):
        env["LD_LIBRARY_PATH"] = os.pathsep.join(
            filter(None, (env["LCM_ASLI_Z3LIB"], env.get("LD_LIBRARY_PATH")))
        )
    checked(
        "frontend-counterexamples",
        [
            PY,
            HERE / "review/minimal_frontends.py",
            Path(legacy) / "asli",
            Path(legacy) / "prelude.asl",
            reference_tool,
        ],
    )
    checked(
        "concatenation-rules",
        [PY, HERE / "review/concat_overlap.py", herd, reference_tool],
    )
    checked(
        "workload-inventory",
        [PY, HERE / "review/inventory.py", old / "source", "--out", out / "inventory"],
    )
    for name in ("helpers.csv", "sites.csv"):
        if (out / "inventory" / name).read_bytes() != (
            HERE / "review" / name
        ).read_bytes():
            raise ValueError(f"regenerated inventory differs: {name}")
    for raw, stored in [
        ("observations.csv", "observations.csv.gz"),
        ("mutants.csv", "mutants.csv"),
        ("decode/decode.csv", "decode.csv"),
    ]:
        data = (HERE / "validation/evidence" / stored).read_bytes()
        if stored.endswith(".gz"):
            data = gzip.decompress(data)
        if (out / "independent" / raw).read_bytes() != data:
            raise ValueError(
                f"independent results differ from frozen observations: {raw}"
            )
    checked(
        "arithmetic-controls",
        [
            PY,
            HERE / "arithmetic_controls.py",
            "--herd",
            herd,
            "--out",
            out / "arithmetic-controls",
        ],
    )
    checked(
        "successor-body-graph",
        ["lean", "-s", "65536", HERE / "review/SuccessorBodies.lean"],
    )
    checked("negative-controls", [PY, HERE / "mutations.py", out])
    old_record = json.loads((old / "replay.json").read_text())
    record = dict(
        predecessor_revision=old_record["revision"],
        predecessor_elapsed_seconds=old_record["elapsed_seconds"],
        predecessor_built_in_separate_stage=a.continue_after_baseline,
        predecessor_modules=sum(
            (old / "source" / "ASL" / (name + ".olean")).exists()
            for name in old_record["stage_seconds"]
        ),
        revision=subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip(),
        finished_utc=datetime.now(timezone.utc).isoformat(),
        elapsed_seconds=round(
            time.monotonic()
            - start
            + (stages["baseline"] if a.continue_after_baseline else 0),
            3,
        ),
        toolchain=env["ELAN_TOOLCHAIN"],
        modules=len(src),
        jobs=a.jobs,
        stage_seconds=stages,
    )
    (out / "replay.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"Language replay passed: {out}", flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out", type=Path)
    p.add_argument("--archive", type=Path)
    p.add_argument("--tool-cache", type=Path)
    p.add_argument(
        "--continue-after-baseline",
        action="store_true",
        help="finish a fresh predecessor replay in the same checkout and output directory",
    )
    p.add_argument("--jobs", type=int, default=4)
    opts = p.parse_args()
    if opts.jobs < 1:
        p.error("--jobs must be positive")
    run(opts)

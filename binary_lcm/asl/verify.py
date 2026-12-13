#!/usr/bin/env python3
"""Fresh replay of the LCM baseline and the pinned ASL workload correspondence."""
from __future__ import annotations

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from datetime import datetime, timezone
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
REPO = LCM.parent
PYTHON = sys.executable
IMPORT = re.compile(r"^import\s+ASL\.(\w+)\s*$", re.MULTILINE)


def checked(label, args, cwd, log, env):
    start = time.monotonic()
    with log.open("w") as output:
        p = subprocess.run(list(map(str, args)), cwd=cwd, env=env,
                           stdout=output, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(f"{label} failed, see {log}\n" + "\n".join(log.read_text().splitlines()[-20:]))
    return round(time.monotonic() - start, 3)


def replay(args):
    env = os.environ.copy()
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    # Generated sources may live outside the checkout. Pin the same compiler
    # for every cwd, including the independent mutation experiments.
    env["ELAN_TOOLCHAIN"] = (REPO / "lean-toolchain").read_text().strip()
    baseline = LCM / ".build"
    baseline.mkdir(exist_ok=True)
    default_parent = baseline / "asl-replays"
    default_parent.mkdir(exist_ok=True)
    out = args.out.resolve() if args.out else Path(tempfile.mkdtemp(prefix="replay-", dir=default_parent))
    out.mkdir(exist_ok=True, parents=True)
    if any(out.iterdir()):
        raise ValueError(f"choose an empty replay output directory: {out}")
    logs = out / "logs"
    logs.mkdir()
    start = time.monotonic()
    stages = {}
    def run(name, command, cwd=REPO):
        print(name, flush=True)
        stages[name] = checked(name, command, cwd, logs / (name + ".log"), env)
    if not args.reuse_baseline:
        run("original-LCM", [PYTHON, LCM / "verify.py"])
    if not (baseline / "joined/BinaryLCM/Producer.olean").is_file():
        raise ValueError("the LCM producer must be rebuilt first")
    cache = out / "source"
    cmd = [PYTHON,HERE / "source/prepare.py","--out",cache]
    if args.archive:
        cmd += ["--archive",args.archive.resolve()]
    run("official-release",cmd)
    xml = cache / "xml"
    gen = cache / "ASL"
    run("integer-sources",[PYTHON,HERE / "ASL/ParserInputs.py",xml / "shared_pseudocode.xml",gen / "ReaderInputs.lean"])
    run("platform-sources",[PYTHON,HERE / "ASL/PlatformInputs.py",xml,gen / "PlatformInputs.lean"])
    run("branch-sources",[PYTHON,HERE / "control_source.py",xml,gen])
    run("operation-sources",[PYTHON,HERE / "operation_source.py",cache,gen / "OperationSource.lean"])
    run("specialisations",[PYTHON,HERE / "core_certificates.py",cache,gen / "CoreCache.lean"])
    run("decoder-negative",[PYTHON,HERE / "source/check_negatives.py","--out",cache])

    packages = Path(env.get("LCM_PACKAGE_DIR", REPO / ".lake/packages")).resolve()
    upstream = Path(env.get("UPSTREAM_DIR", baseline / "isa/code-verification")).resolve()
    pkgs = json.loads((REPO / "lake-manifest.json").read_text())["packages"]
    roots = [cache, baseline / "joined", baseline / "isa/lean", LCM / "math/.build", LCM / "machine/.build",
             upstream / "arm64-semantics/Arm64/.lake/build/lib/lean"]
    roots += [packages / item["name"] / ".lake/build/lib/lean" for item in pkgs]
    env["LEAN_PATH"] = os.pathsep.join(map(str,roots))
    version = subprocess.check_output(["lean","--version"],cwd=REPO,env=env,text=True).strip()
    sources = {}
    for p in sorted([*(HERE / "ASL").glob("*.lean"), *gen.glob("*.lean")]):
        if p.stem in sources:
            raise ValueError(f"duplicate task module: {p.stem}")
        sources[p.stem] = p
    deps = {k:set(IMPORT.findall(p.read_text())) for k,p in sources.items()}
    missing = set.union(*deps.values()) - sources.keys()
    if missing:
        raise ValueError(f"missing task modules: {missing}")

    def compile_module(name):
        path = sources[name]
        return checked(name, ["lean","-j","2","-s","65536","-o",gen / (name+".olean"),Path("ASL")/path.name],
                       path.parent.parent, logs/(name+".log"),env)
    done, submitted, pending = set(), set(), {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while len(done) < len(sources):
            for name in sorted(sources.keys() - submitted, key=lambda k: (k != "DecodeParameters", k)):
                if len(pending) >= args.jobs:
                    break
                if deps[name] <= done:
                    pending[pool.submit(compile_module,name)] = name
                    submitted.add(name)
            if not pending:
                raise RuntimeError(f"unresolved module dependencies: {sources.keys()-done}")
            ready,_ = wait(pending, return_when=FIRST_COMPLETED)
            for task in ready:
                name = pending.pop(task)
                stages[name] = task.result()
                done.add(name)
                print(f"{name} {stages[name]}s",flush=True)
    run("kernel-mutations",[PYTHON,HERE / "mutations.py",cache,logs])
    print((logs/"Audit.log").read_text(),end="")
    record = dict(revision=subprocess.check_output(["git","rev-parse","HEAD"],cwd=REPO,text=True).strip(),
                  lean=version,finished_utc=datetime.now(timezone.utc).isoformat(),
                  elapsed_seconds=round(time.monotonic()-start,3),stage_seconds=stages,
                  baseline_rebuilt=not args.reuse_baseline,parallel_modules=args.jobs)
    (out/"replay.json").write_text(json.dumps(record,indent=2)+"\n")
    print(f"Verified artifacts and logs in {out}")

if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, help="existing release archive, SHA-256 checked")
    p.add_argument("--out", type=Path, help="empty directory for this replay")
    p.add_argument("--reuse-baseline",action="store_true",help="reuse a freshly built underlying binary_lcm proof")
    p.add_argument("--jobs",type=int,default=3,help="parallel Lean modules")
    opts=p.parse_args()
    if opts.jobs < 1:
        p.error("--jobs must be positive")
    replay(opts)

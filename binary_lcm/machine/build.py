#!/usr/bin/env python3
"""Rebuild every kernel-checked arithmetic trace and join all 454 chunks."""
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import subprocess
import time

HERE = Path(__file__).resolve().parent
BUILD = HERE / ".build"
ROOT = HERE / "BinaryLCM"
ENV = dict(os.environ, LEAN_PATH=str(BUILD))


def compile_module(source):
    relative = source.relative_to(HERE)
    target = (BUILD / relative).with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    started = time.monotonic()
    subprocess.run(["lean", "-s", "65536", "-o", target, relative], cwd=HERE, env=ENV, check=True)
    return relative.as_posix(), round(time.monotonic()-started, 3)


def main():
    started = time.monotonic()
    timings = dict(compile_module(ROOT / path)
                   for path in ["Fast.lean", "Replay.lean", "Hints/States.lean"])
    blocks = sorted((ROOT / "Hints").glob("Block*.lean"))
    if len(blocks) != 57:
        raise ValueError("expected all 57 proof modules")
    with ThreadPoolExecutor(max_workers=int(os.environ.get("LCM_JOBS", 4))) as workers:
        timings.update(workers.map(compile_module, blocks))
    timings.update(compile_module(ROOT / path) for path in ["FixedTrace.lean", "Entry.lean"])
    measurement = {"total_seconds": round(time.monotonic()-started, 3), "modules": timings}
    (BUILD / "timings.json").write_text(json.dumps(measurement, indent=2) + "\n")
    print(f"Checked 454 output chunks in {measurement['total_seconds']} seconds")


if __name__ == "__main__":
    main()

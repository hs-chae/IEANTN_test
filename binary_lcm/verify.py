#!/usr/bin/env python3
"""Replay the recovered C image, the ISA execution, and its mathematical consumer."""
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import filecmp
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
OUT = HERE / ".build"
ISA = OUT / "isa"


def checked(name, args, cwd=HERE, env=None):
    print(f"Checking {name}", flush=True)
    started = time.monotonic()
    log = OUT / f"{name}.log"
    with log.open("w") as stream:
        result = subprocess.run(args, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode:
        lines = log.read_text().splitlines()
        print("\n".join(lines[-35:]), file=sys.stderr)
        raise RuntimeError(f"{name} failed; full output: {log}")
    print(f"Passed {name}", flush=True)
    return name, round(time.monotonic() - started, 3)


def main():
    OUT.mkdir(exist_ok=True)
    started = time.monotonic()
    env = os.environ.copy()
    packages = Path(env.get("LCM_PACKAGE_DIR", REPO / ".lake/packages")).resolve()
    if not (packages / "mathlib/.lake/build/lib/lean/Mathlib.olean").is_file():
        if "LCM_PACKAGE_DIR" in env:
            raise RuntimeError(f"usable pinned mathlib cache missing from {packages}")
        checked("mathlib-cache", ["lake", "exe", "cache", "get"], cwd=REPO)
    env["LCM_PACKAGE_DIR"] = str(packages)
    image = [sys.executable, "verify.py", "--record", OUT / "returned.bin"]
    if emulator := env.get("QEMU_AARCH64"):
        image.extend(["--qemu", emulator])
    elapsed = dict([checked("image", image, HERE / "image", env)])
    with ThreadPoolExecutor(max_workers=3) as pool:
        tasks = [
            pool.submit(checked, "trace", [sys.executable, "build.py"], HERE / "machine", env),
            pool.submit(checked, "isa", ["bash", "build.sh", ISA], HERE / "isa", env),
            pool.submit(checked, "math", [sys.executable, "build.py"], HERE / "math", env),
        ]
        elapsed.update(task.result() for task in tasks)
    upstream = Path(env.get("UPSTREAM_DIR", ISA / "code-verification")).resolve()
    package_names = [p["name"] for p in json.loads((REPO / "lake-manifest.json").read_text())["packages"]]
    search = [OUT / "joined", ISA / "lean", HERE / "machine/.build", HERE / "math/.build",
              upstream / "arm64-semantics/Arm64/.lake/build/lib/lean"]
    search.extend(packages / p / ".lake/build/lib/lean" for p in package_names)
    # Lean chooses a search root for the whole top-level module name. Present
    # every freshly built BinaryLCM module under that one prefix.
    for root in search[1:4]:
        for artifact in (root / "BinaryLCM").rglob("*.olean"):
            target = search[0] / artifact.relative_to(root)
            target.parent.mkdir(parents=True, exist_ok=True)
            if target.exists():
                if not filecmp.cmp(target, artifact, shallow=False):
                    raise RuntimeError(f"conflicting compiled modules: {target} and {artifact}")
            else:
                target.symlink_to(artifact)
    env["LEAN_PATH"] = os.pathsep.join(map(str,search))
    for directory, module in [("isa", "Producer"), ("math", "Final"), ("math", "FinalAudit")]:
        rel = Path("BinaryLCM") / (module + ".lean")
        cmd = ["lean", "-j", env.get("LEAN_JOBS", "8"), "-s", "65536",
               "-o", search[0] / rel.with_suffix(".olean"), rel]
        elapsed.update([checked(module, cmd, HERE / directory, env)])
    audit = (OUT / "FinalAudit.log").read_text()
    print(audit, end="")
    report = {
        "git_revision": subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=REPO, text=True).strip(),
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "elapsed_seconds": round(time.monotonic() - started, 3),
        "stage_seconds": elapsed,
        "scope": "new machine and mathematical proofs rebuilt; pinned generic mathlib dependencies from cache",
    }
    (OUT / "replay.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report,indent=2))


if __name__ == "__main__":
    main()

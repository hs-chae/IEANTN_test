"""Shared pinned upstream tools and process checks for executable ASL validation."""

import hashlib
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
HERD = "6ec92b062e4fccd1e38317fe87ac90fc92fdab6b"
ASLI = "5565e7c78abb72a317940aafdd18b6be845b6640"
BANNER = "Type :? for help\n"


def command(args, cwd, env, stdin=None):
    return subprocess.run(
        list(map(str, args)),
        cwd=cwd,
        env=env,
        input=stdin,
        capture_output=True,
        text=True,
        timeout=900,
    )


def checked(run, label):
    if run.returncode:
        raise RuntimeError(
            f"{label} exited {run.returncode}:\n{run.stderr[-2000:]}\n{run.stdout[-1000:]}"
        )
    return run.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(path, pin):
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=path, text=True
    ).strip()
    if head != pin:
        raise ValueError(f"{path} must be checked out at {pin}")
    subprocess.run(["git", "diff", "--quiet", pin, "--"], cwd=path, check=True)
    return pin


def locate(path, env, relative):
    selected = path or os.environ.get(env)
    if not selected:
        raise ValueError(f"set {env} to the pinned checkout; see validation/README.md")
    checkout = Path(selected).resolve()
    return checkout, checkout / relative

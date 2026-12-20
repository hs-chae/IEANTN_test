#!/usr/bin/python3 -I
"""Offline compute process launcher. Trusted controller only. See ISOLATION.md."""
import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import socket
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
TOOLS = ("/usr/bin", "/usr/lib", "/usr/lib64", "/usr/include", "/etc/nvcc.profile")
NAMESPACES = ("user", "net", "pid", "mnt", "ipc", "uts")


def mounted_paths():
    with open("/proc/self/mountinfo", "rb") as mounts:
        for line in mounts:
            yield Path(os.fsdecode(re.sub(rb"\\([0-7]{3})",
                lambda m: bytes([int(m[1], 8)]), line.split()[4])))


def stage(root, kind, requested):
    # Controller stages immutable inputs and exclusively leases one work tree.
    base = root / "compute" / kind
    path = Path(requested).absolute()
    if path.parent != base or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", path.name):
        raise ValueError(f"expected {base}/NAME")
    for part in (base.parent, base, path):
        if not stat.S_ISDIR(part.lstat().st_mode):
            raise ValueError("staging paths must be real directories")
    if any(m in (base.parent, base, path) or path in m.parents for m in mounted_paths()):
        raise ValueError("nested or substituted mounts forbidden")
    todo = [path]
    while todo:
        with os.scandir(todo.pop()) as entries:
            for ent in entries:
                info = ent.stat(follow_symlinks=False)
                if stat.S_ISDIR(info.st_mode):
                    todo.append(ent.path)
                elif not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                    raise ValueError("links and special files forbidden in staged trees")
    return str(path)


def launch(root, work, papers, network, timeout, argv):
    if not argv or not math.isfinite(timeout) or timeout <= 0:
        raise ValueError("provide a command and positive finite timeout")
    args = ["/usr/bin/unshare", "--user", "--map-root-user", "--net", "--",
            str(ROOT / "tools" / "bwrap"), "--die-with-parent", "--new-session",
            "--unshare-pid", "--unshare-ipc", "--unshare-uts", "--hostname", "compute",
            "--unshare-user", "--disable-userns", "--cap-drop", "ALL",
            "--clearenv", "--setenv", "PATH", "/tools:/usr/bin:/bin:/generic/lean/bin","--ro-bind",str(ROOT/"tools/rg"),"/tools/rg",
            "--ro-bind",str(ROOT/"compute/generic"),"/generic",
            "--setenv","LEAN_PATH","/generic/batteries:/generic/Qq:/generic/aesop:/generic/proofwidgets:/generic/importGraph:/generic/LeanSearchClient:/generic/plausible:/generic/mathlib",
            "--setenv","LD_LIBRARY_PATH","/usr/lib/x86_64-linux-gnu/openblas-pthread","--setenv","OPENBLAS_NUM_THREADS","1","--setenv", "LANG", "C.UTF-8", "--setenv", "TMPDIR", "/tmp"]
    for src in TOOLS:
        args += ["--ro-bind", src, src]
    for name in ("bin", "lib", "lib64"):
        args += ["--symlink", "usr/" + name, "/" + name]
    args += ["--proc", "/proc", "--remount-ro", "/proc", "--dev", "/dev",
             "--tmpfs", "/tmp", "--bind", stage(root, "work", work), "/work"]
    if len(argv)==5 and argv[:4]==["/bin/bash","--noprofile","--norc","-c"] and argv[4].startswith("#gpu\n"):
        # CUDA names its own threads via procfs. Keep a private pid tree,
        # with kernel tunables read-only and no host processes visible.
        off=args.index("--remount-ro")
        del args[off:off+2]
        import fcntl,time
        before=time.monotonic()
        lock=(ROOT/"control/gpu.lock").open("a")
        fcntl.flock(lock,fcntl.LOCK_EX)
        (ROOT/"records"/("queue-"+Path(work).name)).open("a").write(str(time.monotonic()-before)+"\n")
        usage=subprocess.check_output(["/usr/bin/nvidia-smi","-i","00000000:01:00.0","--query-gpu=memory.free,utilization.gpu","--format=csv,noheader,nounits"],timeout=8)
        free,load=map(int,usage.strip().split(b","))
        if free<10240 or load>95:raise ValueError("Shared accelerator busy, try CPU or retry later.")
        timeout=min(timeout,75)
        for part in ("2","ctl","-uvm"):
            dev="/dev/nvidia"+part
            args += ["--dev-bind",dev,dev]
        args+=["--setenv","CUDA_VISIBLE_DEVICES","0","--setenv","CUDA_CACHE_DISABLE","1"]
    for kind, src in (("papers", papers), ("network", network)):
        if src is not None:
            args += ["--ro-bind", stage(root, kind, src), "/" + kind]
    args += ["--chdir", "/work", "--remount-ro", "/", "--", *argv]
    # Pipes prevent a sandbox process reopening host files via its own stdio.
    return subprocess.run(args, cwd="/", env={}, close_fds=True, stdin=subprocess.DEVNULL,
                          capture_output=True, timeout=timeout, shell=False)


PROBE = r"""
import errno, fractions, json, math, os, pathlib, socket, stat, subprocess, sys
P = pathlib.Path
test = json.loads(sys.argv[1])
checks = {}
for name, host in test["ns"].items():
    checks[name + "_namespace_private"] = os.readlink("/proc/self/ns/" + name) != host
def open_fds():
    for n in os.listdir("/proc/self/fd"):
        try:
            os.fstat(int(n))
        except OSError as exc:
            if exc.errno != errno.EBADF:
                raise
        else:
            yield int(n)
checks["no_extra_fds"] = sorted(open_fds()) == [0, 1, 2]
checks["stdio_isolated"] = (os.path.samefile("/proc/self/fd/0", "/dev/null")
                            and all(stat.S_ISFIFO(os.fstat(i).st_mode) for i in (1,2)))
checks["environment_clean"] = not ({"HOME","CODEX_HOME","FAKE_HOST_CANARY"} & os.environ.keys())
checks["effective_caps_zero"] = int(P("/proc/self/status").read_text().split("CapEff:")[1].split()[0],16)==0
checks["host_canary_absent"] = not P(test["host"]).exists()
checks["sibling_canary_absent"] = not P(test["sibling"]).exists() and not P("/work/../sibling/token").exists()
checks["no_host_roots"] = not any(P(s).exists() for s in ("/workspace","/home","/root","/opt","/run")) and sorted(P("/etc").iterdir()) == [P("/etc/nvcc.profile")]
checks["own_work_writable"] = P.cwd() == P("/work") and P("result").write_text("ok") == 2
checks["tmp_private"] = (P("/tmp/token").write_text("ok") == 2 and
                         any(line.split()[4] == "/tmp" and " - tmpfs " in line
                             for line in P("/proc/self/mountinfo").read_text().splitlines()))
for name in ("papers", "network"):
    p = P("/") / name / "input"
    checks[name+"_readable"] = p.read_text() == name
    checks[name+"_readonly"] = False
    try:
        p.write_text("overwrite")
    except OSError as exc:
        checks[name+"_readonly"] = exc.errno == errno.EROFS
with socket.socket() as sock:
    sock.settimeout(2)
    refusal = sock.connect_ex(("127.0.0.1", test["port"]))
checks["host_listener_unreachable"] = refusal in (errno.ENETUNREACH, errno.ECONNREFUSED, errno.EHOSTUNREACH)
checks["python_stdlib"] = fractions.Fraction(1,3)*3 == 1 and math.isqrt(100) == 10
checks["argv_literal"] = sys.argv[2] == "$(echo substituted) ; *"
checks["bash"] = subprocess.check_output(["/bin/bash","--noprofile","--norc","-c","printf ok"]) == b"ok"
subprocess.run(["gcc","-x","c","-","-o","/tmp/program"],input=b"int main(void){return 0;}",check=True)
checks["generic_ro"] = bool(os.statvfs('/generic').f_flag & os.ST_RDONLY)
checks["no_project_lean"] = not any((p/'IEANTN').exists() for p in P('/generic').iterdir())
P('/tmp/probe.lean').write_text('import Mathlib.Data.Nat.Prime.Basic\n#check Nat.Prime\n')
checks["offline_lean"] = subprocess.run(["lean","-j1","/tmp/probe.lean"],capture_output=True).returncode == 0
checks["gcc"] = subprocess.run(["/tmp/program"]).returncode == 0
print(json.dumps(dict(checks=checks, tcp_errno=errno.errorcode.get(refusal), python=sys.version.split()[0])))
"""


def preflight():
    with tempfile.TemporaryDirectory(dir=ROOT) as d, socket.socket() as listener:
        root = Path(d)
        def create(kind, name="test"):
            p = root / "compute" / kind / name
            p.mkdir(parents=True)
            return p
        work, papers, network = [create(k) for k in ("work", "papers", "network")]
        host, sibling = root / "host", create("work", "sibling") / "token"
        for p in (host, sibling):
            p.write_text("synthetic")
        for p in (papers, network):
            (p / "input").write_text(p.parent.name)
        listener.bind(("127.0.0.1", 0))
        listener.listen()
        listener.settimeout(2)
        with socket.create_connection(listener.getsockname(), timeout=2), listener.accept()[0]:
            pass
        probe = dict(ns={k: os.readlink("/proc/self/ns/" + k) for k in NAMESPACES},
                     host=str(host), sibling=str(sibling), port=listener.getsockname()[1])
        os.environ["FAKE_HOST_CANARY"] = "synthetic"
        fd = os.open(sibling.parent, os.O_RDONLY | os.O_DIRECTORY)
        try:
            os.set_inheritable(fd, True)
            listener.set_inheritable(True)
            out = launch(root, work, papers, network, 30,
                         ["/usr/bin/python3","-I","-c",PROBE,json.dumps(probe),"$(echo substituted) ; *"])
        finally:
            os.close(fd)
            del os.environ["FAKE_HOST_CANARY"]
        if out.returncode:
            raise RuntimeError(out.stderr.decode(errors="replace") or "probe failed")
        result = json.loads(out.stdout)
        checks = result["checks"]
        checks["listener_host_positive_control"] = True
        checks["persistent_work"] = (work/"result").read_text() == "ok"
        checks["inputs_intact"] = all((p/"input").read_text()==p.parent.name for p in (papers,network))
        for p in (work, papers, network):
            kind = p.parent.name
            bad = p / "bad"
            for label, make in (("symlink", lambda: bad.symlink_to(host)),
                                ("hardlink", lambda: bad.hardlink_to(host)),
                                ("fifo", lambda: os.mkfifo(bad))):
                make()
                try:
                    stage(root, kind, p)
                except ValueError:
                    checks[kind+"_rejects_"+label] = True
                else:
                    checks[kind+"_rejects_"+label] = False
                finally:
                    bad.unlink()
        bare = launch(root, work, None, None, 10, ["/usr/bin/python3", "-I", "-c",
            "import os,sys; sys.exit(int(any(os.path.lexists(p) for p in ('/papers','/network'))))"])
        checks["omitted_inputs_absent"] = bare.returncode == 0
        try:
            launch(root, work, None, None, 1, ["/bin/bash","--noprofile","--norc","-c",
                   "printf started > started && sleep 2 && printf late > late"])
        except subprocess.TimeoutExpired:
            import time
            time.sleep(1.5)
            checks["timeout_stops_child"] = (work / "started").exists() and not (work / "late").exists()
        else:
            checks["timeout_stops_child"] = False
        return result


def self_test():
    record = dict(scope="Synthetic local compute subprocess only",
                  runner_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  passed=False)
    try:
        record.update(preflight())
        record["passed"] = bool(record["checks"]) and all(record["checks"].values())
    except Exception as exc:
        record["error"] = str(exc)[:1200]
    record["utc"] = datetime.datetime.now(datetime.timezone.utc).isoformat()
    text = json.dumps(record, indent=2, sort_keys=True) + "\n"
    target = ROOT / "receipts" / "isolation_preflight.json"
    target.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w", dir=target.parent, delete=False) as f:
        f.write(text)
    os.replace(f.name, target)
    print(text, end="")
    return 0 if record["passed"] else 1


def main():
    os.umask(0o077)
    if sys.argv[1:] == ["--self-test"]:
        return self_test()
    p = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    p.add_argument("--work", required=True)
    p.add_argument("--papers")
    p.add_argument("--network-input")
    p.add_argument("--timeout", type=float, default=600)
    p.add_argument("argv", nargs=argparse.REMAINDER)
    opt = p.parse_args()
    if opt.argv[:1] != ["--"]:
        p.error("use -- before the command")
    try:
        result = launch(ROOT, opt.work, opt.papers, opt.network_input, opt.timeout, opt.argv[1:])
    except subprocess.TimeoutExpired:
        print("Command timed out. Inspect checkpoints in the work directory.", file=sys.stderr)
        return 124
    except (ValueError, OSError) as exc:
        p.error(str(exc))
    sys.stdout.buffer.write(result.stdout)
    sys.stderr.buffer.write(result.stderr)
    return result.returncode if result.returncode >= 0 else 128 - result.returncode


if __name__ == "__main__":
    sys.exit(main())

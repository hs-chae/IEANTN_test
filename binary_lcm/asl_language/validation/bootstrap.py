"""Build the pinned external interpreters in an isolated cache (Linux x86-64)."""

import argparse
import hashlib
import os
from pathlib import Path
import platform
import shutil
import subprocess
import urllib.request

HERD = "6ec92b062e4fccd1e38317fe87ac90fc92fdab6b"
ASLI = "5565e7c78abb72a317940aafdd18b6be845b6640"
OPAM_SHA = "30da8eb20c8f4cfd3818db867d85f26df1ca5ca27cb25910c0235c5a02e12d3b"
OPAM_REPO = "615c20356c202f0e50ee5b3903c92b878de7c2a8"
PACKAGES = [
    "dune.3.17.2",
    "menhir.20240715",
    "zarith.1.14",
    "ocamlfind.1.9.8",
    "num.1.6",
    "z3.4.7.1",
    "ott.0.29",
    "linenoise.1.5.1",
    "pprint.20211129",
    "ocamlbuild.0.16.1",
]


def run(*args, cwd=None, env=None):
    subprocess.run([str(s) for s in args], env=env, cwd=cwd, check=True)


def checkout(path, url, rev):
    if not path.exists():
        run("git", "init", "-q", path)
    if subprocess.run(
        ["git", "cat-file", "-e", rev + "^{commit}"],
        cwd=path,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
    ).returncode:
        run("git", "fetch", "--depth=1", "--quiet", url, rev, cwd=path)
    if not subprocess.run(
        ["git", "rev-parse", "--verify", "--quiet", "HEAD"],
        cwd=path,
        stdout=subprocess.DEVNULL,
    ).returncode:
        if (
            subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=path, text=True
            ).strip()
            != rev
        ):
            raise ValueError(f"{path} points at a different commit")
    else:
        run("git", "checkout", "--detach", "-q", rev, cwd=path)
    run("git", "diff", "--quiet", rev, "--", cwd=path)


def bootstrap(cache, jobs=8):
    cache = Path(cache).resolve()
    cache.mkdir(exist_ok=True, parents=True)
    herd = cache / "herdtools7"
    hist = cache / "asl-interpreter-arm"
    checkout(herd, "https://github.com/herd/herdtools7.git", HERD)
    checkout(hist, "https://github.com/ISANexus/asl-interpreter-arm.git", ASLI)
    root = cache / "opam-root"
    bindir = cache / "bin"
    bindir.mkdir(exist_ok=True)
    env = dict(os.environ, OPAMROOT=str(root), OPAMSWITCH="lang", OPAMJOBS=str(jobs))
    env["PATH"] = str(bindir) + os.pathsep + env["PATH"]
    local = bindir / "opam"
    if not local.exists():
        if platform.system() != "Linux" or platform.machine() != "x86_64":
            raise RuntimeError(
                "supply the pinned opam 2.4.1 binary in CACHE/bin on this host"
            )
        urllib.request.urlretrieve(
            "https://github.com/ocaml/opam/releases/download/2.4.1/opam-2.4.1-x86_64-linux",
            local,
        )
        if hashlib.sha256(local.read_bytes()).hexdigest() != OPAM_SHA:
            raise ValueError("wrong opam digest")
        local.chmod(0o755)
    if subprocess.check_output([local, "--version"], text=True).strip() != "2.4.1":
        raise ValueError("require opam 2.4.1")
    # Z3 4.7.1's original OCaml package needs Python 2.7 and GMP headers.
    # On Jammy, extract distribution packages to a private sysroot (no sudo).
    if not shutil.which("python2.7", path=env["PATH"]) or not (
        Path("/usr/include/x86_64-linux-gnu/gmp.h").exists()
        or Path("/usr/include/gmp.h").exists()
    ):
        if "VERSION_CODENAME=jammy" not in Path("/etc/os-release").read_text():
            raise RuntimeError(
                "install Python 2.7 and GMP development headers for the historical build, or supply prebuilt checkouts"
            )
        debs = cache / "debs"
        debs.mkdir(exist_ok=True)
        sysroot = cache / "sysroot"
        sysroot.mkdir(exist_ok=True)
        run(
            "apt-get",
            "download",
            "libgmp-dev",
            "python2.7",
            "python2.7-minimal",
            "libpython2.7-stdlib",
            "libpython2.7-minimal",
            cwd=debs,
        )
        for deb in sorted(debs.glob("*.deb")):
            run("dpkg-deb", "-x", deb, sysroot)
        py = bindir / "python2.7"
        if not py.exists():
            py.symlink_to(sysroot / "usr/bin/python2.7")
        libs = sysroot / "usr/lib/x86_64-linux-gnu"
        so = (libs / "libgmp.so").readlink()
        if not (libs / so).exists():
            (libs / so).symlink_to(Path("/usr/lib/x86_64-linux-gnu") / so)
        for k, val in {
            "CPATH": sysroot / "usr/include/x86_64-linux-gnu",
            "LIBRARY_PATH": libs,
            "PKG_CONFIG_PATH": libs / "pkgconfig",
        }.items():
            env[k] = str(val) + (os.pathsep + env[k] if env.get(k) else "")
    if not (root / "config").is_file():
        spec = cache / "opam-repository"
        checkout(spec, "https://github.com/ocaml/opam-repository.git", OPAM_REPO)
        run(
            local,
            "init",
            "--bare",
            "--disable-sandboxing",
            "--no-setup",
            "-y",
            "default",
            spec,
            env=env,
        )
    if not (root / "lang/bin/ocamlopt").exists():
        run(
            local,
            "switch",
            "create",
            "lang",
            "ocaml-base-compiler.4.14.2",
            "-y",
            env=env,
        )
    run(
        local,
        "install",
        "--switch",
        "lang",
        "--assume-depexts",
        "-y",
        *PACKAGES,
        env=env,
    )
    run(
        local,
        "exec",
        "--switch",
        "lang",
        "--",
        "dune",
        "build",
        "--root",
        herd / "asllib",
        "--profile",
        "release",
        "./aslref.exe",
        env=env,
    )
    run(local, "exec", "--switch", "lang", "--", "make", "-C", hist, "asli", env=env)
    return herd, hist, root / "lang/lib/z3"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("cache", type=Path)
    p.add_argument("--jobs", type=int, default=8)
    args = p.parse_args()
    print(bootstrap(args.cache, args.jobs))

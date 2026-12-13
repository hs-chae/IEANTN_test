#!/usr/bin/env python3
"""Rebuild and compare the independent ISA and both original model lanes."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LCM = ROOT / "binary_lcm"
PY = sys.executable
CFG = json.loads((HERE / "interface/primecover.json").read_text())


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def same(a, b):
    if a.read_bytes() != b.read_bytes():
        raise ValueError(f"replay differs: {a} vs {b}")


class Replay:
    def __init__(self, a):
        self.a = a
        self.out = a.out.resolve()
        self.out.mkdir(parents=True, exist_ok=True)
        self.env = dict(
            os.environ, ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip()
        )
        self.env.pop("LEAN_PATH", None)
        self.timing = {}
        self.artifacts = {}
        if digest(a.archive) != CFG["arm"]["sha256"]:
            raise ValueError("Arm archive digest differs")
        self.dm = (
            a.dm
            or Path(self.env.get("UPSTREAM_DIR", LCM / ".build/isa/code-verification"))
        ).resolve()
        self.sb = a.sb.resolve()
        self.base = (
            self.out / "predecessor"
            if a.predecessor is None
            else a.predecessor.resolve()
        )
        self.xml = self.out / "xml"
        self.pkg = Path(
            self.env.get("LCM_PACKAGE_DIR", ROOT / ".lake/packages")
        ).resolve()
        self.search = [
            LCM / ".build/joined",
            LCM / "math/.build",
            LCM / "machine/.build",
            LCM / ".build/isa/lean",
            self.dm / "arm64-semantics/Arm64/.lake/build/lib/lean",
        ]
        self.search += [
            self.pkg / p["name"] / ".lake/build/lib/lean"
            for p in json.loads((ROOT / "lake-manifest.json").read_text())["packages"]
        ]

    def run(self, name, cmd, cwd=ROOT, search=None, outputs=None):
        env = self.env.copy()
        if search is not None:
            env["LEAN_PATH"] = os.pathsep.join(str(p) for p in search)
        start = time.monotonic()
        dest = outputs or self.out / (name + ".log")
        with dest.open("wb") as log:
            proc = subprocess.run(
                [str(x) for x in cmd],
                cwd=cwd,
                env=env,
                stdout=log,
                stderr=subprocess.STDOUT if outputs is None else None,
            )
        if proc.returncode:
            raise RuntimeError(f"{name} failed; see {dest}")
        self.timing[name] = round(time.monotonic() - start, 3)
        print(f"{name} {self.timing[name]} s", flush=True)
        return dest

    def prepare(self):
        self.xml.mkdir(exist_ok=True)
        with tarfile.open(self.a.archive, "r:gz") as archive:
            for member in archive:
                if (
                    member.isfile()
                    and member.name.endswith(".xml")
                    and (
                        Path(member.name).parent.name == "ISA_A64_xml_v86A-2019-12"
                        or member.name == "./ISA_A64_xml_v86A-2019-12_OPT/dfb_dsb.xml"
                    )
                ):
                    p = self.xml / Path(member.name).name
                    data = archive.extractfile(member).read()
                    if p.exists() and p.read_bytes() != data:
                        raise ValueError(f"XML basename collision: {p}")
                    p.write_bytes(data)
        f = self.run("elf-contract", [PY, HERE / "interface/freeze.py"])
        same(f, HERE / "interface/primecover.json")
        if self.a.part in ("all", "baseline"):
            if self.a.predecessor is None:
                self.run(
                    "predecessor-full",
                    [
                        PY,
                        LCM / "asl_language/verify.py",
                        "--archive",
                        self.a.archive,
                        "--jobs",
                        self.a.jobs,
                        "--out",
                        self.base,
                    ],
                )
            r = json.loads((self.base / "replay.json").read_text())
            p = json.loads((self.base / "baseline/replay.json").read_text())
            if (
                not p["baseline_rebuilt"]
                or not r["stage_seconds"]
                or "kernel-mutations" not in p["stage_seconds"]
            ):
                raise ValueError("incomplete predecessor")
            self.run(
                "baseline-source-identity",
                [
                    "git",
                    "diff",
                    "--exit-code",
                    r["revision"],
                    "--",
                    "binary_lcm",
                    "lean-toolchain",
                ],
            )
            self.artifacts["predecessor"] = dict(
                revision=r["revision"],
                elapsed_seconds=r["elapsed_seconds"],
                modules=r["modules"],
                sha256=digest(self.base / "replay.json"),
            )

    def fresh(self):
        work = self.out / "fresh"
        if work.exists():
            raise ValueError(
                f"use a new output directory; existing clean build at {work}"
            )
        shutil.copytree(
            HERE / "fresh", work, ignore=shutil.ignore_patterns(".lake", "__pycache__")
        )
        expected = HERE / "fresh"
        self.run("extract-engine-image", [PY, "scripts/extract.py", self.xml], work)
        for k in ["build_fixture", "build_steps", "build_certificate"]:
            self.run(k, [PY, "scripts/" + k + ".py"], work)
        for p in sorted(work.rglob("*.lean")):
            same(p, expected / p.relative_to(work))
        self.run(
            "fresh-lake",
            [
                "lake",
                "build",
                "ISAIndependent",
                "ISAIndependent.Application.Additional",
            ],
            work,
        )
        self.run(
            "fresh-leanchecker",
            [
                "lake",
                "env",
                "leanchecker",
                "-v",
                "ISAIndependent.Application.Additional",
                "ISAIndependent",
            ],
            work,
        )
        self.run(
            "fresh-samples",
            ["lake", "env", "lean", "--run", "diagnostic/StepProbe.lean"],
            work,
        )
        same(self.out / "fresh-samples.log", expected / "diagnostic/steps.tsv")
        for k in ["Axioms", "ApplicationAxioms", "AdditionalAxioms"]:
            self.run(
                "fresh-" + k, ["lake", "env", "lean", "audit/" + k + ".lean"], work
            )
        ole = self.out / "consumer"
        (ole / "ISAConsumer").mkdir(parents=True, exist_ok=True)
        search = [ole, work / ".lake/build/lib/lean", *self.search]
        for k in ["Result", "Closed", "Audit"]:
            self.run(
                "consumer-" + k,
                [
                    "lean",
                    "-s",
                    "65536",
                    "-o",
                    ole / "ISAConsumer" / (k + ".olean"),
                    "ISAConsumer/" + k + ".lean",
                ],
                HERE / "application",
                search,
            )
        closure = (self.out / "consumer-Audit.log").read_text()
        if (
            "reaches FreshA64.stepIn" not in closure
            or "excludes Arm64.decode" not in closure
        ):
            raise ValueError("missing value ancestry")
        self.artifacts["independent_kernel_root"] = "ISAConsumer.quantitative_positive"

    def broad(self):
        data = self.out / "data"
        data.mkdir(exist_ok=True)
        self.run(
            "decoder-inventory",
            [
                PY,
                HERE / "broad/inventory.py",
                "--dm",
                self.dm,
                "--sb",
                self.sb,
                "--xml",
                self.xml,
                "--elf",
                LCM / "image/primecover.elf",
                "--out",
                data,
            ],
        )
        for p in sorted(data.iterdir()):
            same(p, HERE / "broad/data" / p.name)
        libs = self.out / "original-lean"
        libs.mkdir(exist_ok=True)
        search = [libs, *self.search]
        for name in [
            "DeepMindProbe",
            "BranchLaws",
            "DivideReturn",
            "AddImmediate",
            "Controls",
        ]:
            self.run(
                name,
                ["lean", "-s", "65536", "-o", libs / (name + ".olean"), name + ".lean"],
                HERE / "broad",
                search,
            )
        for mode, inputname, outputname in [
            ("decode", "probes", "dm-decode"),
            ("states", "sites", "dm-states"),
            ("states-split", "sites", "dm-split-states"),
            ("broad", "probes", "dm-broad-rwx"),
            ("broad-split", "probes", "dm-broad-split"),
        ]:
            log = self.run(
                "original-dm-" + mode,
                [
                    "lean",
                    "--run",
                    "DeepMindProbe.lean",
                    mode,
                    data / (inputname + ".tsv"),
                ],
                HERE / "broad",
                search,
            )
            file = data / (outputname + ".tsv.gz")
            if log.read_bytes() != gzip.decompress(
                (HERE / "broad/data" / file.name).read_bytes()
            ):
                raise ValueError("original DM " + mode)
            file.write_bytes(gzip.compress(log.read_bytes(), mtime=0))
        comparison = self.out / "comparison"
        self.run(
            "compare-native",
            [
                PY,
                HERE / "broad/compare.py",
                "--data",
                data,
                "--dm",
                self.dm,
                "--fresh",
                HERE / "fresh",
                "--hol",
                self.out / "hol"
                if (self.out / "hol/probes.tsv").exists()
                else HERE / "hol",
                "--out",
                comparison,
            ],
        )
        for p in sorted(comparison.iterdir()):
            same(p, HERE / "broad/results" / p.name)

    def hol(self):
        self.run(
            "native-hol",
            [
                PY,
                HERE / "hol/replay.py",
                self.sb,
                self.a.hol.resolve(),
                HERE / "broad/data/probes.tsv",
                self.out / "hol",
            ],
        )
        for name in ("probes", "families", "symbolic", "observations"):
            same(self.out / "hol" / (name + ".tsv"), HERE / "hol" / (name + ".tsv"))

    def execute(self):
        started = time.monotonic()
        self.prepare()
        for name in ("fresh", "hol", "broad"):
            if self.a.part in (name, "all"):
                getattr(self, name)()
        result = dict(
            revision=subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
            ).strip(),
            part=self.a.part,
            seconds=round(time.monotonic() - started, 3),
            stages=self.timing,
            artifacts=self.artifacts,
        )
        (self.out / "receipt.json").write_text(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, required=True)
    p.add_argument("--dm", type=Path)
    p.add_argument("--sb", type=Path, required=True)
    p.add_argument("--hol", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument(
        "--predecessor",
        type=Path,
        help="accept a completed prior baseline replay after checking its source identity",
    )
    p.add_argument("--jobs", type=int, default=6)
    p.add_argument(
        "--part", choices=["all", "fresh", "hol", "broad", "baseline"], default="all"
    )
    args = p.parse_args()
    args.archive = args.archive.resolve()
    Replay(args).execute()

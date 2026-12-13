#!/usr/bin/env python3
"""Rebuild and compare the independent ISA and both original model lanes."""

import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import shutil
import shlex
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


def contents(p):
    if p.exists():
        return p.read_bytes()
    return gzip.decompress(Path(str(p) + ".gz").read_bytes())


def same(a, b):
    if contents(a) != contents(b):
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
        self.env["UPSTREAM_DIR"] = str(self.dm)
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
        self.run(
            "original-dm-source",
            [
                "git",
                "-C",
                self.dm,
                "diff",
                "--exit-code",
                CFG["revisions"]["arm64_semantics"],
                "--",
                "arm64-semantics/Arm64/Trusted",
            ],
        )
        self.run(
            "original-sb-source",
            [
                "git",
                "-C",
                self.sb,
                "diff",
                "--exit-code",
                CFG["revisions"]["s2n_bignum"],
                "--",
                "arm/proofs",
                "common",
            ],
        )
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
        self.run(
            "semantic-mutations",
            [PY, HERE / "audit/mutate.py", self.out / "mutated-models"],
        )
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
            "LogicalDomain",
            "FPSelect",
            "BranchProjection",
            "Controls",
        ]:
            self.run(
                name,
                ["lean", "-s", "65536", "-o", libs / (name + ".olean"), name + ".lean"],
                HERE / "broad",
                search,
            )
        self.run(
            "negative-controls",
            [PY, HERE / "broad/negative.py", self.out / "mutants"],
            search=search,
        )
        parameter_file = self.out / "logical-input.tsv"
        self.run("logical-parameters", [PY, HERE / "broad/bitmask.py", parameter_file])
        self.run(
            "logical-native-lean",
            ["lean", "--run", "DeepMindProbe.lean", "decode", parameter_file],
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
        self.run(
            "proof-ranking",
            [
                PY,
                HERE / "broad/proof_scope.py",
                comparison / "form-evidence.csv",
                comparison / "proof-scope.csv",
            ],
        )
        native_hol = (
            self.out / "hol"
            if (self.out / "hol/logical.tsv").is_file()
            else HERE / "hol"
        )
        logical = self.run(
            "check-logical-masks",
            [
                PY,
                HERE / "broad/logical_check.py",
                parameter_file,
                self.out / "logical-native-lean.log",
                native_hol / "logical.tsv",
            ],
        )
        same(logical, HERE / "evidence/logical.json")
        step_file = native_hol / "broad_steps.tsv"
        window_file = native_hol / "memory_windows.tsv"
        if not step_file.exists():
            step_file = Path(str(step_file) + ".gz")
        if not window_file.exists():
            window_file = Path(str(window_file) + ".gz")
        self.run(
            "shared-state-projections",
            [
                PY,
                HERE / "broad/shared_steps.py",
                "--dm",
                data / "dm-broad-split.tsv.gz",
                "--hol",
                step_file,
                "--memory-windows",
                window_file,
                "--out",
                comparison / "shared-state-outcomes.tsv",
            ],
        )
        for p in sorted(comparison.iterdir()):
            same(p, HERE / "broad/results" / p.name)

    def transfer(self):
        work = self.out / "fresh"
        if not (work / ".lake/build").is_dir():
            self.fresh()
        valid = self.out / "transfer-env"
        valid.write_text(
            "export LEAN_PATH="
            + shlex.quote(os.pathsep.join(map(str, self.search)))
            + "\n"
        )
        old = self.env.copy()
        self.env.update(
            DM_ROOT=str(self.dm / "arm64-semantics"),
            FRESH_ROOT=str(work),
            FRESH_APP_ROOT=str(work),
            TRANSFER_OUT=str(self.out / "transfer"),
            LCM_MATH_ENV=str(valid),
            CONSUMER_OLEANS=str(self.out / "consumer"),
        )
        try:
            self.run("upstream-transport", ["bash", HERE / "transfer/verify.sh"])
        finally:
            self.env = old

    def fp(self):
        p = self.out / "fp"
        shutil.copytree(
            HERE / "fp", p, ignore=shutil.ignore_patterns(".lake", "__pycache__")
        )
        # Re-extract all producer images before compiling their trusted consumers.
        for k in ("fftw", "nu"):
            self.run("fp-image-" + k, [PY, "tools/images.py", k], p)
        self.run("fp-strict-image", [PY, "tools/strict_images.py"], p)
        self.run("fft-dynamic-image", [PY, "tools/fft_image.py"], p)
        self.run("fft-scalar-image", [PY, "tools/scalar_image.py"], p)
        self.run("fp-arm-forms", [PY, "tools/arm_receipts.py", self.a.archive], p)
        same(p / "audit/arm-forms.tsv", HERE / "fp/audit/arm-forms.tsv")
        for f in (p / "FreshFP").rglob("*.lean"):
            same(f, HERE / "fp" / f.relative_to(p))
        env = self.env.copy()
        self.env["LEAN_NUM_THREADS"] = "4"
        try:
            self.run(
                "fp-build",
                [
                    "lake",
                    "build",
                    "FreshFP.Flat",
                    "FreshFP.Nu",
                    "FreshFP.StrictReturn",
                    "FreshFP.FFTStrict",
                    "FreshFP.FFTComplete",
                    "FreshFP.Rounding",
                    "FreshFP.ScalarComplete",
                    "FreshFP.ScalarInventory",
                ],
                p,
            )
            for audit in (
                "FoldedFFTW",
                "StrictAxioms",
                "FFTCompleteAxioms",
                "ScalarAxioms",
            ):
                self.run(
                    "fp-" + audit,
                    ["lake", "env", "lean", "audit/" + audit + ".lean"],
                    p,
                )
            self.run(
                "fp-leanchecker",
                [
                    "lake",
                    "env",
                    "leanchecker",
                    "-v",
                    "FreshFP.Flat",
                    "FreshFP.Nu",
                    "FreshFP.StrictReturn",
                    "FreshFP.FFTStrict",
                    "FreshFP.FFTComplete",
                    "FreshFP.Rounding",
                    "FreshFP.ScalarComplete",
                    "FreshFP.ScalarInventory",
                ],
                p,
            )
        finally:
            self.env = env

    def fp_process(self):
        libs = self.out / "fp/.lake/build/lib/lean"
        if not (libs / "FreshFP/DecodedScalar.olean").exists():
            self.fp()
        self.run(
            "process-to-first-write",
            [
                PY, HERE / "fp_process/tools/rebuild.py", "--fp-oleans", libs,
                "--out", self.out / "fp-process", "--jobs", min(8, self.a.jobs),
                "--verify-sources",
            ],
        )

    def hol(self):
        logical = self.out / "logical-input.tsv"
        self.run("hol-logical-parameters", [PY, HERE / "broad/bitmask.py", logical])
        self.run(
            "native-hol",
            [
                PY,
                HERE / "hol/replay.py",
                self.sb,
                self.a.hol.resolve(),
                HERE / "broad/data/probes.tsv",
                self.out / "hol",
                "--logical",
                logical,
                "--fp-words",
                HERE / "fp_comparison/words.tsv",
                "--folded-elf", HERE / "fp/inputs/nu-folded.elf",
                "--strict-nu-elf", HERE / "fp/inputs/nu-fenv-strict.elf",
                "--scalar-elf", HERE / "fp/inputs/fftw-scalar.elf",
            ],
        )
        for name in (
            "probes",
            "families",
            "symbolic",
            "observations",
            "logical",
            "logical_facts",
            "rotated_fields",
            "prefix",
            "add_immediate",
            "supplement_results",
            "raw_branches",
            "fp_probes",
            "fp_folded",
            "fp_strict_nu",
            "fp_scalar",
            "fp_scalar_path",
            "window_proofs",
            "control_table",
            "domain",
            "domain_facts",
            "broad_steps",
        ):
            same(self.out / "hol" / (name + ".tsv"), HERE / "hol" / (name + ".tsv"))

        native = self.out / "hol"
        mem_out = native / "memory_windows.tsv"
        self.run(
            "hol-memory-windows",
            [PY, HERE / "hol/memory_windows.py", native / "broad_steps.tsv", mem_out],
        )
        same(mem_out, HERE / "hol/memory_windows.tsv")
        d = self.run(
            "hol-domain",
            [
                PY,
                HERE / "hol/domain_check.py",
                native,
                native / "probes.tsv",
                native / "supplement_results.tsv",
                native / "logical.tsv",
            ],
        )
        same(d, HERE / "hol/domain_summary.json")

    def fp_hol(self):
        directory = self.out / "fp-hol"
        self.run(
            "original-hol-folded-fftw",
            [PY, HERE / "fp_hol/replay.py", self.sb, self.a.hol.resolve(), directory],
        )
        receipts = []
        for p in (directory / "receipt.json", HERE / "fp_hol/receipt.json"):
            r = json.loads(p.read_text())
            del r["elapsed_seconds"]
            receipts.append(r)
        if receipts[0] != receipts[1]:
            raise ValueError("original folded FFTW replay differs")

    def fp_compare(self):
        directory = HERE / "fp_comparison"
        self.run(
            "original-dm-vector-fmul-theorem",
            ["lean", "-s", "65536", "VectorGap.lean"],
            directory,
            self.search,
        )
        data = self.out / "fp-words.tsv"
        self.run("fp-words", [PY, directory / "words.py", HERE / "fp/inputs", data])
        same(data, directory / "words.tsv")
        decoded = self.run(
            "fp-original-dm-decode",
            ["lean", "--run", HERE / "broad/DeepMindProbe.lean", "decode", data],
            search=self.search,
        )
        runs = self.out / "fp-original-runs"
        runs.mkdir(exist_ok=True)
        for k in (
            "fftw-output",
            "nu-folded",
            "nu-fenv-strict",
            "fftw-strict",
            "fftw-scalar",
        ):
            dest = runs / (k + ".tsv")
            self.run(
                "dm-fp-" + k,
                [
                    "lean",
                    "-s",
                    "65536",
                    "--run",
                    "OriginalRun.lean",
                    k,
                    HERE / "fp/inputs" / (k + ".elf"),
                ],
                directory,
                self.search,
                dest,
            )
            same(dest, directory / "runs" / dest.name)
        process = self.run(
            "dm-fp-scalar-process",
            ["lean", "-s", "65536", "--run", "OriginalRun.lean", "fftw-process",
             HERE / "fp/inputs/fftw-scalar.elf"],
            directory,
            self.search,
        )
        same(process, directory / "runs/fftw-process.tsv")
        observation = process.read_text().splitlines()
        reference = [int(row.split()[-1], 16) for row in
                     (HERE / "fp/inputs/fftw-fixed-native.txt").read_text().splitlines()]
        if len(observation) != 5 or list(map(int, observation[-1].split(","))) != reference:
            raise ValueError("original scalar ELF did not return all 17 expected words")
        hol = self.out / "hol/fp_probes.tsv"
        report = self.run(
            "fp-pairs",
            [
                PY,
                directory / "check.py",
                data,
                decoded,
                hol if hol.exists() else HERE / "hol/fp_probes.tsv",
                runs,
                HERE / "fp",
            ],
        )
        same(report, directory / "summary.json")

    def census(self):
        native = self.out / "native-dm"
        self.run(
            "clean-dm-clone",
            ["git", "clone", "--quiet", "--shared", "--no-checkout", self.dm, native],
        )
        self.run(
            "clean-dm-revision",
            ["git", "checkout", "--detach", CFG["revisions"]["arm64_semantics"]],
            native,
        )
        self.run(
            "clean-dm-decoder-libraries",
            [
                "lake",
                "build",
                "+Arm64.Trusted.ISA.Semantics",
                "+Arm64.Trusted.ISA.Decode:dynlib",
                "+Arm64.Trusted.ISA.Syntax:dynlib",
            ],
            native / "arm64-semantics/Arm64",
        )
        self.run(
            "original-execution-object-binding",
            [PY, HERE / "audit/original_objects.py", native, self.dm],
        )
        out = self.out / "census"
        self.run(
            "all-original-dm-words",
            [
                PY,
                HERE / "census/run.py",
                "--dm",
                native,
                "--jobs",
                min(self.a.jobs, 24),
                "--output",
                out,
            ],
        )
        self.run("all-dm-recount", [PY, HERE / "census/verify.py", out])
        hol = self.out / "hol-domain-inputs"
        hol.mkdir(exist_ok=True)
        # Normalization utilities consume native plain files; storage-only compression is transparent here.
        for path in (HERE / "hol").iterdir():
            if path.is_file() and (
                path.suffix in (".tsv", ".json") or path.name.endswith(".tsv.gz")
            ):
                name = path.name.removesuffix(".gz")
                source = self.out / "hol" / name
                (hol / name).write_bytes(
                    contents(source)
                    if source.exists()
                    else contents(HERE / "hol" / name)
                )
        self.run(
            "joint-domains",
            [
                PY,
                HERE / "census/join_hol.py",
                "--hol",
                hol,
                "--results",
                out,
                "--output",
                out,
            ],
        )
        self.run(
            "joint-recount",
            [PY, HERE / "census/direct_join.py", "--hol", hol, "--results", out],
        )
        for name in (
            "ast.tsv",
            "counts.tsv",
            "pairs.tsv",
            "joint.json",
            "joint.tsv",
            "joint_witnesses.tsv",
        ):
            same(out / name, HERE / "census/results" / name)
        r = json.loads((out / "summary.json").read_text())
        frozen = json.loads((HERE / "census/results/summary.json").read_text())
        for field in (
            "accepted",
            "rejected",
            "words",
            "bitmap_sha256",
            "generated_c_sha256",
        ):
            if r[field] != frozen[field]:
                raise ValueError("clean original decoder mismatch: " + field)

    def execute(self):
        started = time.monotonic()
        source_revision = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True
        ).strip()
        runner_sha256 = digest(Path(__file__))
        self.prepare()
        for name in ("fresh", "transfer", "fp", "fp_process", "hol", "fp_hol", "broad", "census", "fp_compare"):
            if self.a.part in (name, "all"):
                getattr(self, name)()
        result = dict(
            revision_at_start=source_revision,
            runner_sha256=runner_sha256,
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
        "--part",
        choices=[
            "all",
            "fresh",
            "transfer",
            "fp",
            "hol",
            "broad",
            "baseline",
            "census",
            "fp_compare",
            "fp_process",
            "fp_hol",
        ],
        default="all",
    )
    args = p.parse_args()
    args.archive = args.archive.resolve()
    Replay(args).execute()

#!/usr/bin/env python3
"""Build the historical LCM consumer from the source capsule in this checkout."""
import ast
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
import zipfile

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
BUILD = HERE / ".build"
EXTRACTED = BUILD / "lean"
CAPSULE = REPO / "Solutions/LCMSourcePV.v1/capsules/PRIMECOVER_SOURCE_FIRST_V5.zip"
CAPSULE_SHA256 = "6d5ab76156c8b6a2442c836c2cb472b141466df19de3aa0cd1069c5514681963"
NODES = ("IEANTN.Vocabulary.PrimeGaps", "IEANTN.Nodes.Lcm.v2.Conclusions",
         "IEANTN.Nodes.Dusart2018.v1.Conclusions")
HISTORICAL = tuple("E1Tertiary." + name for name in
                   ("LcmBase", "LcmConstant", "LcmTail", "LcmSurplus"))
SOURCE_MODEL = ("LCMSourcePV.RestrictedC",) + tuple(
    "LCMSourcePV.PrimeCover." + name for name in
    ("Math", "Trial", "Search", "Trace", "Factors", "Memory", "Sound", "Source", "Execution"))
LOCAL = ("BinaryLCM.Math", "BinaryLCM.ReferenceData", "BinaryLCM.Reference",
         "BinaryLCM.SourceAlgorithm", "BinaryLCM.MathAudit")


def run():
    if hashlib.sha256(CAPSULE.read_bytes()).hexdigest() != CAPSULE_SHA256:
        raise ValueError("PrimeCover source capsule changed")
    manifest = json.loads((REPO / "lake-manifest.json").read_text())
    package_dir = Path(os.environ.get("LCM_PACKAGE_DIR", REPO / manifest["packagesDir"])).resolve()
    paths = [str(BUILD)]
    for item in manifest["packages"]:
        package = package_dir / item["name"]
        revision = subprocess.check_output(["git", "-C", package, "rev-parse", "HEAD"], text=True)
        if revision.strip() != item["rev"]:
            raise ValueError(f'{package}: expected pinned revision {item["rev"]}')
        subprocess.run(["git", "-C", package, "diff", "--quiet", "HEAD", "--"], check=True)
        paths.append(str(package / ".lake/build/lib/lean"))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
    compiler = subprocess.check_output(["elan", "which", "lean"], cwd=REPO, text=True).strip()
    print(subprocess.check_output([compiler, "--version"], text=True).strip(), flush=True)
    with zipfile.ZipFile(CAPSULE) as archive:
        c_source = archive.read("primecover/source-only-v2/c/primecover.c")
        if c_source != (HERE.parent / "image/primecover.c").read_bytes():
            raise ValueError("binary build input differs from historical primecover.c")
        c_path = BUILD / "c/primecover.c"
        c_path.parent.mkdir(parents=True, exist_ok=True)
        c_path.write_bytes(c_source)
        for module in (*HISTORICAL, *SOURCE_MODEL):
            filename = module.replace(".", "/") + ".lean"
            dest = EXTRACTED / filename
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(archive.read("primecover/source-only-v2/lean/" + filename))
        source = archive.read(
            "primecover/source-only-v2/lean/LCMSourcePV/PrimeCover/Certified3273D125.lean"
        ).decode()
        factor_text = source.split("def factors : List (List Nat) := ", 1)[1].split(
            "\ntheorem checked", 1)[0]
        factors = ast.literal_eval(factor_text)
        rows = json.loads(archive.read("primecover/source-only-v2/EXPECTED_OUTPUTS.json"))["rows"]
        row, = (r for r in rows if (r["start"], r["tail"], r["den"], r["fuel"]) ==
                (3273, 89693, 125, 512))
        words = (HERE / "BinaryLCM/ReferenceData.lean").read_text().split(
            "def reference : List Nat :=", 1)[1].split("end BinaryLCM", 1)[0]
        if ast.literal_eval(words.strip()) != row["output"] or len(factors) != len(row["output"]):
            raise ValueError("historical vector or factor-row count disagrees with reference")
        if any(type(d) != int or d < 0 for row_factors in factors for d in row_factors):
            raise ValueError("malformed composite range factor")
        data = EXTRACTED / "BinaryLCM/FactorData.lean"
        data.parent.mkdir(exist_ok=True)
        data.write_text("namespace BinaryLCM\ndef historicalFactors : List (List Nat) := " +
                        json.dumps(factors) + "\nend BinaryLCM\n")
    elapsed = {}
    for module in (*NODES, *HISTORICAL, *SOURCE_MODEL, "BinaryLCM.FactorData", *LOCAL):
        source_root = REPO if module in NODES else HERE if module in LOCAL else EXTRACTED
        stem = Path(*module.split("."))
        obj = (BUILD / stem).with_suffix(".olean")
        obj.parent.mkdir(parents=True, exist_ok=True)
        start = time.monotonic()
        subprocess.run([compiler, "-s", "65536", "-o", obj, stem.with_suffix(".lean")],
                       cwd=source_root, env=env, check=True)
        elapsed[module] = round(time.monotonic() - start, 3)
        print(f"{module}: {elapsed[module]} s", flush=True)
    (BUILD / "timings.json").write_text(json.dumps(elapsed, indent=2) + "\n")


if __name__ == "__main__":
    run()

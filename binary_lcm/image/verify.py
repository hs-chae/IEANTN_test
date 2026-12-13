#!/usr/bin/env python3
"""Rebuild the artifact, compare loaded code, run the fixed case and check the record."""
from argparse import ArgumentParser
import hashlib
import json
from math import isqrt
from pathlib import Path
import platform
import shutil
import struct
import subprocess
import tempfile
import time
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
START, TAIL, DEN, CAPACITY = 3273, 89693, 125, 512


def checked(condition, message):
    if not condition:
        raise ValueError(message)


def run(argv, **kwargs):
    start = time.perf_counter()
    result = subprocess.run(argv, cwd=HERE, check=True, **kwargs)
    return result, time.perf_counter() - start


def validate_provenance():
    capsule = HERE.parents[1] / "Solutions/LCMSourcePV.v1/capsules/PRIMECOVER_SOURCE_FIRST_V5.zip"
    with ZipFile(capsule) as archive:
        historical = {
            "primecover.c": "source-only-v2/c/primecover.c",
            "historical/cover_3273_d125.c": "source-only-v2/c/drivers-ast/cover_3273_d125.c",
            "historical/reference.bin": "full-source-namespace-final-v1/work/proof/3273-d125.words.bin",
        }
        for local, archived in historical.items():
            checked((HERE / local).read_bytes() == archive.read("primecover/" + archived),
                    "different from the baseline capsule: " + local)


def validate_record(data):
    checked(len(data) % 8 == 0, "partial uint64_t")
    count, *primes = [v for (v,) in struct.iter_unpack("<Q", data)]
    checked(count == 454 and len(primes) == count and count <= CAPACITY, "count or capacity")
    previous = START
    for p in primes:
        checked(previous < TAIL and previous < p and DEN * p < (DEN + 1) * previous,
                "ordering or strict gap")
        checked(p > 1 and all(p % d for d in range(2, isqrt(p) + 1)), "composite output")
        previous = p
    checked(primes[-1] >= TAIL, "tail not reached")
    return count, primes


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--qemu", help="path to qemu-aarch64 or qemu-aarch64-static")
    parser.add_argument("--record", type=Path, help="save the actual eight-byte count and prime words")
    args = parser.parse_args()
    validate_provenance()
    emulator = args.qemu
    if platform.machine() not in ("aarch64", "arm64") and not emulator:
        emulator = shutil.which("qemu-aarch64") or shutil.which("qemu-aarch64-static")
        checked(emulator, "on this host give --qemu /path/to/qemu-aarch64-static")
    with tempfile.TemporaryDirectory() as tmp:
        artifact = Path(tmp) / "primecover.elf"
        _, build_time = run([HERE / "build.sh", artifact])
        checked(artifact.read_bytes() == (HERE / "primecover.elf").read_bytes(), "whole ELF mismatch")
        _, bind_time = run(["python3", "binding.py", artifact, "--mutation-test"])
        _, proof_time = run(["lean", "-o", Path(tmp) / "PrimeCoverImage.olean", "PrimeCoverImage.lean"])
        command = [emulator, artifact] if emulator else [artifact]
        result, runtime = run(command, stdout=subprocess.PIPE)
        checked((HERE / "historical/reference.bin").read_bytes() == result.stdout,
                "output differs from historical reference")
        count, primes = validate_record(result.stdout)
        if args.record:
            args.record.write_bytes(result.stdout)
        report = {
            "build_seconds": round(build_time, 6),
            "binding_seconds": round(bind_time, 6),
            "image_lean_seconds": round(proof_time, 6),
            "execution_seconds_including_process_startup": round(runtime, 6),
            "host_architecture": platform.machine(),
            "execution": "emulated" if emulator else "native",
            "output_words_excluding_count": count,
            "output_bytes": len(result.stdout),
            "first_prime": primes[0], "last_prime": primes[-1],
            "output_sha256": hashlib.sha256(result.stdout).hexdigest(),
        }
        print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()

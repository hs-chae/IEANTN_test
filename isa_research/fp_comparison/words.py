"""Read named routines from ELF sections; generate unique raw inputs for the original decoders."""

import argparse
from collections import defaultdict
import csv
from pathlib import Path
import struct
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "fp/tools"))
from elf import ELF

SYMBOLS = {
    "fftw-output.elf": ("fftw_output",),
    "nu-folded.elf": ("fks2_value",),
    "nu-fenv-strict.elf": ("fks2_value",),
    "fftw-strict.elf": ("main", "n1_8", "t2_8", "mt_fftw_direct", "mt_fftw_twiddle"),
    "fftw-scalar.elf": (
        "fftw_output",
        "mt_compute",
        "n1_8",
        "t2_8",
        "mt_fftw_direct",
        "mt_fftw_twiddle",
    ),
}


def main(inputs, scalar, out):
    words = defaultdict(list)
    for name, symbols in SYMBOLS.items():
        p = scalar if name == "fftw-scalar.elf" and scalar else inputs / name
        e = ELF(p)
        for sym in symbols:
            addr, n = e.symbols[sym]
            for i, (w,) in enumerate(struct.iter_unpack("<I", e.bytes(addr, n))):
                words[w].append(f"{name}/{sym}/{addr + 4 * i:08x}")
    with out.open("w") as f:
        tab = csv.writer(f, delimiter="\t", lineterminator="\n")
        tab.writerow(["word", "sites"])
        for w, sites in sorted(words.items()):
            tab.writerow([f"{w:08x}", " ".join(sites)])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--scalar", type=Path)
    a = p.parse_args()
    main(a.inputs, a.scalar, a.out)

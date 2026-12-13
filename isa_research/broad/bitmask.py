"""Official A64 logical-immediate domain and independent minimized aliases."""

from collections import Counter
import csv
from pathlib import Path
import sys


def arm(sf, n, r, s):
    length = ((n << 6) | (63 ^ s)).bit_length() - 1
    if (not sf and n) or length < 1:
        return None
    size = 1 << length
    levels = size - 1
    if s & levels == levels:
        return None
    rotate = r & levels
    unit = (1 << ((s & levels) + 1)) - 1
    val = ((unit >> rotate) | (unit << (size - rotate))) & ((1 << size) - 1)
    width = 64 if sf else 32
    return sum(val << k for k in range(0, width, size)), levels


def main(output):
    counts = Counter()
    with output.open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(
            ["word", "sf", "N", "immr", "imms", "arm_mask", "canonical_word", "status"]
        )
        for sf in range(2):
            for n in range(2):
                for r in range(64):
                    for s in range(64):
                        w = 0x12000000 | (sf << 31) | (n << 22) | (r << 16) | (s << 10)
                        ref = arm(sf, n, r, s)
                        status = (
                            "reserved"
                            if ref is None
                            else ("alias" if r & ~ref[1] else "canonical")
                        )
                        counts[status] += 1
                        canonical = (
                            (w & ~(63 << 16)) | ((r & ref[1]) << 16) if ref else None
                        )
                        writer.writerow(
                            [
                                f"{w:08x}",
                                sf,
                                n,
                                r,
                                s,
                                "" if not ref else format(ref[0], "x"),
                                "" if canonical is None else format(canonical, "08x"),
                                status,
                            ]
                        )
    print(dict(counts))


if __name__ == "__main__":
    main(Path(sys.argv[1]))

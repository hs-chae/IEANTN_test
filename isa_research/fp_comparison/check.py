"""Check fixed numeric outputs and distinguish missing decoder and execution semantics."""

import csv
import json
from pathlib import Path
import sys
from collections import Counter, defaultdict


def read(p):
    with p.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def main(words, dm, hol, runs, fp):
    dm = {r["word"]: r["result"] for r in read(dm)}
    hol = {r["word"]: r["status"] for r in read(hol)}
    sites = defaultdict(Counter)
    seen = defaultdict(set)
    for row in read(words):
        w = row["word"]
        for site in row["sites"].split():
            image = site.split("/")[0]
            sites[image]["sites"] += 1
            sites[image]["dm_decoded_sites"] += dm[w] == "accepted"
            sites[image]["sb_decoded_sites"] += hol[w] == "accepted"
            seen[image].add(w)
    expected = [
        int(s.split()[-1], 16)
        for s in (fp / "inputs/fftw-fixed-native.txt").read_text().splitlines()
    ]
    nu = 0x3EA54461706C938B
    output = {}
    for name, r in sites.items():
        k = name.removesuffix(".elf")
        img, stop, steps, pc, flags, values = (
            (runs / (k + ".tsv")).read_text().strip().split("\t")
        )
        ws = list(map(int, values.split(",")))
        assert img == k and len(ws) == (1 if k.startswith("nu") else 17)
        if k == "fftw-strict":
            assert (
                "unsupported AdvSIMD" in stop and "FMUL" in stop and int(pc) == 0x210B2C
            )
        else:
            assert stop == "stop" and ws == ([nu] if k.startswith("nu") else expected)
            assert int(flags) == (16 if k in ("fftw-scalar", "nu-fenv-strict") else 0)
        output[k] = dict(
            r,
            distinct=len(seen[name]),
            sb_distinct_rejected=sum(hol[w] == "rejected" for w in seen[name]),
            dm_runtime_stop=stop,
            steps=int(steps),
            pc=hex(int(pc)),
            fpsr=int(flags),
            matches_reference=stop == "stop",
        )
    print(json.dumps(output, indent=2, sort_keys=True))


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))

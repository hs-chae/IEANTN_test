"""Compare all available native common steps; retain nondeterminism and symbolic projections."""

import argparse
from collections import Counter
from pathlib import Path
import re

from compare import indexed
from inventory import write


def compare(dm_path, hol_path, output, memory_windows=None):
    dm = indexed(dm_path, ["word", "seed"])
    hol = indexed(hol_path, ["word", "seed"])
    windows = indexed(memory_windows, ["word", "seed"]) if memory_windows else {}
    pairs = []
    for key in sorted(hol):
        if key not in dm:
            continue
        a, b = dm[key], hol[key]
        status = a["status"]
        h = b["outcome"]
        mem = windows.get(key, {})
        observed = []
        unequal = []
        pending = []
        fields = [
            ("pc", a["pc"], b["pc"]),
            ("sp", a["sp"], b["sp"]),
            ("nzcv", format(int(a["nzcv"]), "04b"), b["nzcv_bits"]),
            ("gpr", a["x0_to_x30"], b["x0_to_x30"]),
            ("simd", a["q0_to_q31"], b["q0_to_q31"]),
            (
                "memory_window",
                str(
                    int.from_bytes(
                        bytes(map(int, a["bytes_at_store_target"].split(","))), "little"
                    )
                ),
                mem.get("probe_bytes64_decimal") or b["probe_bytes64_decimal"],
            ),
        ]
        if h == "singleton":
            for label, dmv, holv in fields:
                if not re.fullmatch(r"[0-9]+(?:,[0-9]+)*", holv or ""):
                    pending.append(label)
                else:
                    observed.append(label)
                    if dmv != holv:
                        unequal.append(label)
        if h != "singleton":
            relation = h
        elif status != "Arm64.ExecStatus.Running":
            relation = "dm_" + status.split(".")[-1].split()[0].lower()
        elif unequal:
            relation = "projection_disagreement"
        elif pending:
            relation = "partially_compared"
        else:
            relation = "equal_on_listed_projection"
        flags = a["fpsr"]
        ev = " ".join(sorted(set(re.findall(r"Event\w+", b["full_update_or_error"]))))
        pairs.append(
            [
                *key,
                relation,
                " ".join(observed),
                " ".join(unequal),
                " ".join(pending),
                status,
                flags,
                h,
                ev,
                mem.get("normalization", "direct only"),
            ]
        )
    write(
        output,
        [
            "word",
            "seed",
            "relation",
            "compared",
            "different",
            "symbolic",
            "dm_status",
            "dm_fpsr",
            "hol_outcome",
            "hol_events_syntax",
            "memory_evidence",
        ],
        pairs,
        "\t",
    )
    return dict(Counter(p[2] for p in pairs))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for k in ["dm", "hol", "out"]:
        ap.add_argument("--" + k, type=Path, required=True)
    ap.add_argument("--memory-windows", type=Path)
    a = ap.parse_args()
    print(compare(a.dm, a.hol, a.out, a.memory_windows))

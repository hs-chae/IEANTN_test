"""Attach actually proved family predicates to each source row, without promoting sampled words."""

import argparse
import csv
from pathlib import Path

from inventory import write

# The fixed bits of a source row must imply this family's mask, not merely intersect it.
FAMILIES = [
    (
        "branch",
        0x7C000000,
        0x14000000,
        "branchProjected",
        "ISA_FETCHED_B / ISA_FETCHED_BL",
        "paired original PC/link laws; HOL also records events",
    ),
    (
        "ret",
        0xFFFFFC1F,
        0xD65F0000,
        "retAllStates",
        "ISA_FETCHED_RET",
        "paired original target laws; HOL records a jump",
    ),
    (
        "add_imm",
        0x1F800000,
        0x11000000,
        "addAllStates",
        "ISA_ADD_WORD / ISA_ADDS_NZCV and 16 raw forms",
        "all original encodings on both sides; global flag-state transport open",
    ),
    (
        "udiv",
        0x7FE0FC00,
        0x1AC00800,
        "div32AllStates / div64AllStates",
        "ISA_UDIV_FETCH_STUCK",
        "proved one-sided support; full original HOL cannot execute",
    ),
    (
        "sdiv",
        0x7FE0FC00,
        0x1AC00C00,
        "original decode sampled",
        "ISA_SDIV_NONE",
        "original HOL universal gap; original Lean universal family law open",
    ),
    (
        "logical_imm",
        0x1F800000,
        0x12000000,
        "Logical.logicalDomain",
        "ISA_ROTATE_MOD; complete field gate",
        "raw DM acceptance proved; original HOL field table, minimized alias all-register native facts",
    ),
    (
        "fcsel",
        0xFF200C00,
        0x1E200C00,
        "select32 / select64",
        "ISA_FCSEL_BITS",
        "action-level bit selection; validity and width guards remain explicit",
    ),
]


def main(evidence, dest):
    with evidence.open() as f:
        inp = list(csv.DictReader(f))
    rows = []
    for r in inp:
        m, v = int(r["mask"], 16), int(r["value"], 16)
        found = [
            (k, dm, sb, sc)
            for k, mask, tag, dm, sb, sc in FAMILIES
            if m & mask == mask and v & mask == tag
        ]
        rows.append(
            [
                r["row_source"],
                r["form"],
                r["mask"],
                r["value"],
                " / ".join(f[0] for f in found),
                " | ".join(f[1] for f in found),
                " | ".join(f[2] for f in found),
                " | ".join(f[3] for f in found)
                or "sampled or inventory only; full semantic pair theorem open",
                "open: original HOL and Lean full allowed-outcome correspondence under explicit observation relation",
            ]
        )
    write(
        dest,
        [
            "row_source",
            "form",
            "mask",
            "value",
            "matching_root_families",
            "lean_evidence",
            "hol_evidence",
            "current_scope",
            "residual",
        ],
        rows,
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("evidence", type=Path)
    p.add_argument("dest", type=Path)
    a = p.parse_args()
    main(a.evidence, a.dest)

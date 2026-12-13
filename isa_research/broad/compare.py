"""Join independent native outputs without interpreting either candidate's operands."""

import argparse
from collections import Counter, defaultdict
import csv
import gzip
import json
from pathlib import Path
import re

from inventory import DM, source, write


def rows(p, sep="\t"):
    opener = gzip.open if p.suffix == ".gz" else open
    with opener(p, "rt", newline="") as f:
        return list(csv.DictReader(f, delimiter=sep))


def indexed(p, fields):
    records = rows(p)
    by = {tuple(r[k] for k in fields): r for r in records}
    if len(records) != len(by):
        raise ValueError(f"duplicate input keys in {p}")
    return by


def form_inventory(a, dm, sb, probes):
    out = a.out
    groups = defaultdict(set)
    outcomes = {}
    for key in dm:
        (w,) = key
        outcomes[w] = {
            (True, True): "both",
            (True, False): "dm_only",
            (False, True): "sb_only",
            (False, False): "neither",
        }[dm[key]["result"] == "accepted", sb[key]["status"] == "accepted"]
        for label in probes[key]["source"].split():
            groups[label].add(w)
    write(
        out / "native-decode-pairs.tsv",
        ["word", "native_acceptance", "dm_ast", "original_hol_action"],
        (
            (w, outcomes[w], dm[w,]["ast"], sb[w,]["action_or_error"])
            for w in sorted(outcomes)
        ),
        "\t",
    )
    counts = Counter(outcomes.values())
    levels = ["both", "dm_only", "sb_only", "neither"]
    result = []
    for name in ("dm", "sb", "xml"):
        for r in rows(a.data / (name + "-patterns.csv"), ","):
            c = Counter(outcomes[w] for w in groups[r["id"]])
            result.append(
                [
                    name,
                    r["id"],
                    r["mask"],
                    r["value"],
                    r["source_or_action"],
                    sum(c.values()),
                    *[c[k] for k in levels],
                    "sampled original decodes; consult focused theorem index; residual guards/operands/states open",
                ]
            )
    write(
        out / "form-evidence.csv",
        [
            "row_source",
            "form",
            "mask",
            "value",
            "implementation_or_official_file",
            "sample_words",
            *levels,
            "evidence_and_open_obligation",
        ],
        result,
    )
    return dict(counts)


def constructors(a, dm):
    src = source(a.dm, DM, "arm64-semantics/Arm64/Trusted/ISA/Syntax.lean")
    ev = source(a.dm, DM, "arm64-semantics/Arm64/Trusted/ISA/Eval.lean")
    lines = src.splitlines()
    seen = Counter()
    for r in dm.values():
        for ty, c in set(re.findall(r"Arm64\.(\w+)\.(\w+)", r["ast"])):
            seen[ty, c] += 1
    result = []
    for m in re.finditer(
        r"^inductive (\w+) [^\n]*\n(.*?)^  deriving", src, re.M | re.S
    ):
        ty, body = m.groups()
        line = src.count("\n", 0, m.start(2)) + 1
        for off, s in enumerate(body.splitlines()):
            if not s.startswith("  | "):
                continue
            for item in s.strip()[2:].split(" | "):
                c = item.split()[0]
                if not re.fullmatch("[A-Za-z_][A-Za-z_0-9]*", c):
                    raise ValueError((line + off, c, lines[line + off - 1]))
                locs = (
                    []
                    if ty != "Instr"
                    else [
                        str(n)
                        for n, line in enumerate(ev.splitlines(), 1)
                        if n >= 2080 and re.search(r"^  \| \." + c + r"\b", line)
                    ]
                )
                result.append(
                    [
                        ty,
                        c,
                        line + off,
                        item,
                        " ".join(locs),
                        seen[ty, c],
                        "pairwise all-state theorem open unless covered by focused theorem index",
                    ]
                )
    if len({r[0] for r in result}) != len(re.findall(r"^inductive ", src, re.M)):
        raise ValueError("syntax census skipped an inductive type")
    write(
        a.out / "dm-syntax.csv",
        [
            "type",
            "constructor",
            "line",
            "parameter_fields",
            "eval_lines",
            "accepted_samples",
            "pairwise_status",
        ],
        result,
    )
    return {
        "types": len({r[0] for r in result}),
        "constructors": len(result),
        "instructions": sum(r[0] == "Instr" for r in result),
        "sampled_instruction_constructors": sum(
            r[0] == "Instr" and r[5] > 0 for r in result
        ),
    }


def states(a):
    fresh = indexed(a.fresh / "diagnostic/steps.tsv", ["site", "seed"])
    sb = indexed(a.hol / "observations.tsv", ["site", "seed"])
    rwx = indexed(a.data / "dm-states.tsv.gz", ["site", "seed"])
    split = indexed(a.data / "dm-split-states.tsv.gz", ["site", "seed"])
    assert fresh.keys() == sb.keys() == rwx.keys() == split.keys() and len(sb) == 82
    output = []
    for k in sorted(sb, key=lambda k: tuple(map(int, k))):
        h, f = sb[k], fresh[k]
        d = split[k]
        assert d["word"] == h["word"] == f"{int(f['word']):08x}"
        raw = (
            f["after_pc"],
            f["sp"],
            f["nzcv"],
            ",".join(f[f"x{i}"] for i in range(31)),
            ",".join(f[f"byte{i}"] for i in range(8)),
        )

        def dtuple(r):
            return tuple(
                r[n] for n in ("pc", "sp", "nzcv", "x0_to_x30", "bytes_at_store_target")
            )

        singleton = h["outcome"] == "singleton"
        hol_match = ""
        if singleton:
            # The original proof provides a complete state update; these probes never change SP/Q.
            term = h["full_update_or_error"]
            assert "write SP " not in term and not re.search(
                r"write [QDSH][0-9]+ ", term
            )
            implied = [165] * 8
            if "EventStore" in term:
                mem = re.search(r"bytes64 \(word (\d+)\)\) \(word (\d+)\)", term)
                assert mem and int(mem[1]) == int(f["probe_address"])
                implied = list(int(mem[2]).to_bytes(8, "little"))
            hol_match = (
                h["pc_out_decimal"],
                "4390912",
                h["nzcv"],
                h["x0_to_x30_decimal"],
                ",".join(map(str, implied)),
            ) == raw
        assert d["fpsr"] == "0" and all(q == "0" for q in d["q0_to_q31"].split(","))
        output.append(
            [
                *k,
                d["word"],
                dtuple(d) == raw,
                dtuple(rwx[k]) == raw,
                h["outcome"],
                hol_match,
                " ".join(
                    sorted(set(re.findall(r"Event\w+", h["full_update_or_error"])))
                ),
                f["checked_unaligned_allowed"],
                f["checked_aligned_required"],
                d["status"],
                rwx[k]["status"],
            ]
        )
    write(
        a.out / "workload-outcomes.tsv",
        [
            "site",
            "seed",
            "word",
            "fresh_raw_equals_dm_split",
            "fresh_raw_equals_dm_rwx",
            "hol_outcomes",
            "hol_singleton_equals_fresh_raw",
            "original_events",
            "fresh_no_data_alignment",
            "fresh_requires_data_alignment",
            "dm_split_status",
            "dm_rwx_status",
        ],
        output,
        "\t",
    )
    return dict(
        rows=len(output),
        fresh_dm_split_equal=sum(r[3] for r in output),
        fresh_dm_rwx_equal=sum(r[4] for r in output),
        hol_singletons=sum(r[5] == "singleton" for r in output),
        hol_singletons_equal=sum(r[6] is True for r in output),
        hol_stuck=sum(r[5] == "none" for r in output),
    )


def main(a):
    a.out.mkdir(exist_ok=True, parents=True)
    dm = indexed(a.data / "dm-decode.tsv.gz", ["word"])
    hol = indexed(a.hol / "probes.tsv", ["word"])
    probes = indexed(a.data / "probes.tsv", ["word"])
    assert probes.keys() == dm.keys() == hol.keys() and len(dm) == 7692
    stats = {
        "decode": form_inventory(a, dm, hol, probes),
        "syntax": constructors(a, dm),
        "workload": states(a),
    }
    for mode, filename in [
        ("split", "dm-broad-split.tsv.gz"),
        ("rwx", "dm-broad-rwx.tsv.gz"),
    ]:
        records = rows(a.data / filename)
        assert len(records) == 2 * sum(r["result"] == "accepted" for r in dm.values())
        stats["dm_execution_" + mode] = dict(
            Counter(r["status"].split(" ", 1)[0] for r in records)
        )
    (a.out / "summary.json").write_text(
        json.dumps(stats, sort_keys=True, indent=2) + "\n"
    )
    print(json.dumps(stats))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    for arg in ("data", "hol", "fresh", "dm", "out"):
        ap.add_argument("--" + arg, type=Path, required=True)
    main(ap.parse_args())

"""Build paired decoder dispatch partitions and fixed probes from pinned sources."""

import argparse
import collections
import csv
from dataclasses import dataclass
from functools import cache
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import xml.etree.ElementTree as ET

DM = "72cffaefbd014bdc9dea1765251eb851cf02914a"
SB = "aa59eba476b9f08fd1f09b6db5ede656f2f48eb0"
SEED = "ieantn-isa-v1"
ALL = 2**32 - 1
MASK = r"\(w &&& (0x[\da-f]+)#32\) == (0x[\da-f]+)#32"


def source(repo, pin, path):
    return subprocess.check_output(
        ["git", "-C", repo, "show", pin + ":" + path], text=True
    )


@dataclass(frozen=True)
class Pattern:
    row: str
    line: int
    mask: int
    value: int
    description: str


def dm_patterns(src):
    lines = src.splitlines()
    start = next(i for i, line in enumerate(lines) if line.startswith("def decode ("))
    end = next(
        i
        for i, line in enumerate(lines[start + 1 :], start + 1)
        if line.startswith("/--")
    )
    rows = []
    for i, line in enumerate(lines[start:end], start):
        if not re.match(r"  (?:else )?if ", line):
            continue
        predicate = re.sub(r"^  (?:else )?if | then$", "", line)
        # Zero is explicitly excluded by the real UDF guard.
        if predicate.endswith(" && w != 0#32"):
            rows.append(
                Pattern("dm.zero", i + 1, ALL, 0, "explicit all-zero rejection")
            )
            predicate = predicate.removesuffix(" && w != 0#32")
        for arm in predicate.split(" || "):
            m = re.fullmatch(MASK, arm)
            if m:
                mask, value = map(lambda h: int(h, 16), m.groups())
            else:
                m = re.fullmatch(r"w == (0x[\da-f]+)#32", arm)
                if not m:
                    raise ValueError((i, arm))
                mask, value = ALL, int(m[1], 16)
            rows.append(
                Pattern(f"dm.{i + 1}", i + 1, mask, value, lines[i - 1].strip())
            )
    # Fallback order is source order in the main decoder: simd-element then scalar.
    fallback = "\n".join(lines[start:end])
    assert fallback.index("match decodeSimdElem w") < fallback.index(
        "(decodeSimdScalar w).map"
    )
    for name, begin, finish in [
        ("elem", "def decodeSimdElem (", "def decodeSimdScalar ("),
        ("scalar", "def decodeSimdScalar (", "def decode ("),
    ]:
        first = next(i for i, line in enumerate(lines) if line.startswith(begin))
        last = next(i for i, line in enumerate(lines) if line.startswith(finish))
        for i, line in enumerate(lines[first:last], first):
            for m in re.finditer(MASK, line):
                mask, value = (int(x, 16) for x in m.groups())
                rows.append(
                    Pattern(
                        f"dm.{name}.{i + 1}",
                        i + 1,
                        mask,
                        value,
                        name + " candidate; inner guards apply",
                    )
                )
    return rows


def sb_patterns(src):
    block = src.split("let decode = new_definition", 1)[1].split("| _ -> NONE`;;", 1)[0]
    offset = src.index(block)
    matches = list(re.finditer(r"^\s*\|\s*\[([^\]]*)\]\s*->", block, re.M))
    if len(matches) != 207:
        raise ValueError("unrecognized original HOL decoder branch")
    rows = []
    for j, m in enumerate(matches):
        mask = value = width = 0
        for f in m[1].split(";"):
            token, _, size = f.strip().partition(":")
            n = int(size or 1)
            width += n
            mask <<= n
            value <<= n
            if re.fullmatch(r"(?:0b[01]+|\d+)", token):
                v = int(token, 0)
                assert v < 1 << n
                mask |= (1 << n) - 1
                value |= v
            elif not re.fullmatch(r"[a-zA-Z_]\w*", token):
                raise ValueError(token)
        assert width == 32
        line = src.count("\n", 0, offset + m.start()) + 1
        body = block[
            m.end() : matches[j + 1].start() if j + 1 < len(matches) else len(block)
        ]
        actions = sorted(set(re.findall(r"\barm_(\w+)\b", body)))
        rows.append(
            Pattern(
                f"sb.{line}", line, mask, value, " ".join(actions) or "dispatch helper"
            )
        )
    return rows


def dissections(rows_a, rows_b):
    """Recursively bisect the entire word space; compress repeated remaining patterns."""

    def initial(rows):
        return tuple((r.row, r.mask, r.value) for r in rows) + (("outside", 0, 0),)

    def child(seq, bit, high):
        result = []
        for name, mask, value in seq:
            if mask & bit and bool(value & bit) != high:
                continue
            m = mask & ~bit
            result.append((name, m, value & ~bit))
            if not m:
                break
        return tuple(result)

    @cache
    def visit(i, a, b):
        if a[0][1] == 0 and b[0][1] == 0:
            return {(a[0][0], b[0][0]): (1 << (i + 1), 0)}
        bit = 1 << i
        result = {}
        for v in (False, True):
            for key, (n, w) in visit(i - 1, child(a, bit, v), child(b, bit, v)).items():
                sample = w | (bit if v else 0)
                count, old = result.get(key, (0, sample))
                result[key] = (n + count, min(old, sample))
        return result

    cells = visit(31, initial(rows_a), initial(rows_b))
    assert sum(c for c, _ in cells.values()) == 1 << 32
    return cells


def diagram(boxes):
    mask = value = 0
    for box in boxes:
        top = int(box.attrib["hibit"])
        for c in box.findall("c"):
            n = int(c.get("colspan", "1"))
            t = (c.text or "").strip()
            # Non-singleton fields, constraints and preferred-bit annotations
            # are deliberately left to the actual decoders in the probe stage.
            if t in ("0", "1") and n == 1:
                mask |= 1 << top
                value |= int(t) << top
            top -= n
    return mask, value


def official(inp):
    for p in sorted(inp.glob("*.xml")):
        if p.name in ("shared_pseudocode.xml", "encodingindex.xml"):
            continue
        root = ET.parse(p).getroot()
        for cls in root.findall(".//classes/iclass"):
            base = diagram(cls.findall("regdiagram/box"))
            for enc in cls.findall("encoding"):
                em, ev = diagram(enc.findall("box"))
                m, v = base
                if (v ^ ev) & m & em:
                    raise ValueError((p.name, enc.get("name")))
                yield Pattern(enc.attrib["name"], 0, m | em, (v & ~em) | ev, p.name)


def write(path, fields, rows, delimiter=","):
    with path.open("w", newline="") as f:
        w = csv.writer(f, delimiter=delimiter, lineterminator="\n")
        w.writerow(fields)
        w.writerows(rows)


def main(a):
    out = a.out
    out.mkdir(parents=True, exist_ok=True)
    stem = "arm64-semantics/Arm64/Trusted/ISA/"
    dp = dm_patterns(source(a.dm, DM, stem + "Decode.lean"))
    sp = sb_patterns(source(a.sb, SB, "arm/proofs/decode.ml"))
    xml = list(official(a.xml))
    cells = dissections(dp, sp)
    probes = collections.defaultdict(set)
    for kind, rows in [("dm", dp), ("sb", sp), ("xml", xml)]:
        write(
            out / (kind + "-patterns.csv"),
            ["id", "source_line", "mask", "value", "source_or_action"],
            (
                (r.row, r.line, f"{r.mask:08x}", f"{r.value:08x}", r.description)
                for r in rows
            ),
        )
        for r in rows:
            for choice in [
                0,
                ALL,
                int.from_bytes(
                    hashlib.sha256((SEED + r.row).encode()).digest()[:4], "big"
                ),
            ]:
                w = r.value | (choice & ~r.mask)
                probes[w].add(r.row)
    write(
        out / "dispatch-partition.csv",
        ["dm_outer", "sb_outer", "words", "witness"],
        ((dm, sb, n, f"{w:08x}") for (dm, sb), (n, w) in sorted(cells.items())),
    )
    for pair, (_, w) in cells.items():
        probes[w].add("/".join(pair))
    exe = a.elf.read_bytes()
    ph = struct.unpack_from("<Q", exe, 32)[0]
    for i in range(struct.unpack_from("<H", exe, 56)[0]):
        t, fl, off, addr, _, size, _, _ = struct.unpack_from(
            "<IIQQQQQQ", exe, ph + 56 * i
        )
        if t == 1 and addr == 0x400000 and fl & 1:
            code = exe[off : off + size]
            break
    assert (
        hashlib.sha256(code).hexdigest()
        == "9efd84878b30469f0331dfc0164ce277a5ffc718c1ab45f76cfa3c236738f624"
    )
    sites = [(f"{w:08x}", i) for i, (w,) in enumerate(struct.iter_unpack("<I", code))]
    write(out / "sites.tsv", ["word", "site"], sites, "\t")
    for w, i in sites:
        probes[int(w, 16)].add(f"site-{i}")
    for w in (
        0xA9407C1F,
        0xD503245F,
        0xD65F03E0,
        0x14000000,
        0x94000000,
        0x1AC00800,
        0x9AC00800,
    ):
        probes[w].add("boundary")
    write(
        out / "probes.tsv",
        ["word", "source"],
        ((f"{w:08x}", " ".join(sorted(refs))) for w, refs in sorted(probes.items())),
        "\t",
    )
    print(
        json.dumps(
            dict(
                dm_rows=len({r.row for r in dp}),
                dm_masks=len(dp),
                sb_rows=len(sp),
                xml_encodings=len(xml),
                cells=len(cells),
                words=2**32,
                probes=len(probes),
            )
        )
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ["dm", "sb", "xml", "elf", "out"]:
        p.add_argument("--" + k, required=True, type=Path)
    main(p.parse_args())

#!/usr/bin/env python3
"""Observe every effective Decode/Postdecode binding for the 41 loaded instructions."""

import argparse
from collections import Counter
import csv
from dataclasses import dataclass
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import struct
from textwrap import indent
from xml.etree import ElementTree as ET

from historical import Source, digest, prepare_prelude, slices
from external_tools import ASLI, BANNER, HERE, REPO, checked, command, locate, sha, tree


@dataclass(frozen=True)
class Binding:
    name: str
    symbol: str
    typ: str
    origin: str


def image_words():
    directory = REPO / "binary_lcm/image"
    elf = directory / "primecover.elf"
    expected = json.loads((directory / "MANIFEST.json").read_text())["files"][elf.name][
        "sha256"
    ]
    if sha(elf) != expected:
        raise ValueError("ELF digest mismatch")
    spec = importlib.util.spec_from_file_location(
        "primecover_binding", directory / "binding.py"
    )
    loader = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(loader)
    _, data = loader.loaded_image(elf.read_bytes())
    words = [w for (w,) in struct.iter_unpack("<I", data)]
    if len(words) != 41:
        raise ValueError("unexpected loaded routine size")
    return words, expected


def support(source):
    enum_names = {}
    blocks = []
    enum_types = [
        "LogicalOp",
        "ShiftType",
        "ExtendType",
        "BranchType",
        "MemOp",
        "AccType",
        "MoveWideOp",
        "ArchVersion",
    ]
    for typ in enum_types:
        paths = [
            p.get("name")
            for p in source.tree.findall(".//ps")
            if p.get("name", "").endswith("/" + typ)
        ]
        if len(paths) != 1:
            raise ValueError(f"expected one release enum {typ}")
        raw = source.helper(paths[0])
        blocks.append(raw)
        definition = re.sub(r"//[^\n]*", "", raw)
        match = re.fullmatch(
            r"\s*enumeration\s+" + typ + r"\s*\{([^}]+)\};\s*", definition
        )
        if not match:
            raise ValueError(f"unknown enum syntax in {typ}")
        names = [x.strip() for x in match[1].split(",")]
        enum_names[typ] = names
        # The value sent over the REPL is the ordinal, mapped back to the exact tag here.
        blocks.append(
            f"integer Observe{typ}({typ} v)\n    case v of\n"
            + "".join(
                f"        when {name} return {j};\n" for j, name in enumerate(names)
            )
            + "    assert FALSE;\n    return -1;"
        )
    blocks += [
        "boolean HasArchVersion(ArchVersion v)\n    assert FALSE;\n    return FALSE;",
        source.helper("aarch64/functions/pac/pac/HavePACExt"),
        source.helper("aarch64/instrs/integer/shiftreg/DecodeShift"),
        source.helper("aarch64/instrs/extendreg/DecodeRegExtend"),
        "integer ObserveBits(bits(N) v)\n    return 2^N + cvt_bits_uint(v);",
    ]
    return blocks, enum_names


def wrapper(site, page, encoding, xml, enum_names):
    doc = ET.parse(xml / page)
    classes = [
        ic
        for ic in doc.findall(".//iclass")
        if ic.find(f"encoding[@name='{encoding}']") is not None
    ]
    if len(classes) != 1:
        raise ValueError(f"missing unique encoding {encoding} in {page}")
    ic = classes[0]
    statements, bindings, passages = [], [], {}
    for box in ic.findall("regdiagram/box[@name]"):
        name = box.attrib["name"]
        high, width = int(box.attrib["hibit"]), int(box.get("width", 1))
        symbol = (
            name
            if re.fullmatch(r"[A-Za-z_]\w*", name)
            else "ObservedField" + str(len(bindings))
        )
        bindings.append(Binding(name, symbol, "bits", "field"))
        statements.append(
            f"bits({width}) {symbol} = loaded[{high}:{high + 1 - width}];"
        )
    ps = ic.findall("ps_section/ps") + doc.findall(
        "ps_section/ps[@secttype='Shared Decode']"
    )
    if [p.get("secttype") for p in ps] not in (
        ["noheading"],
        ["noheading", "Shared Decode"],
    ):
        raise ValueError(f"unexpected source block boundaries in {page}")
    decl = re.compile(
        r"^\s*(integer|boolean|bits\([^)]+\)|"
        + "|".join(enum_names)
        + r")\s+(\w+)\s*(?:=|;)"
    )
    for p in ps:
        stage = "decode" if p.get("secttype") == "noheading" else "postdecode"
        raw = "".join(p.find("pstext").itertext())
        passages[stage] = digest(raw)
        statements.append(slices(raw.strip("\n")))
        for line in raw.splitlines():
            m = decl.match(line)
            if m:
                typ, name = m.groups()
                bindings.append(
                    Binding(
                        name, name, "bits" if typ.startswith("bits(") else typ, stage
                    )
                )
    if len({b.name for b in bindings}) != len(bindings):
        raise ValueError(f"unsupported field/local shadowing at {site}")
    statements.append("case observed of")
    for j, b in enumerate(bindings):
        if b.typ == "integer":
            expression = b.symbol
        elif b.typ == "boolean":
            expression = f"if {b.symbol} then 1 else 0"
        elif b.typ == "bits":
            expression = f"ObserveBits({b.symbol})"
        elif b.typ in enum_names:
            expression = f"Observe{b.typ}({b.symbol})"
        else:
            raise ValueError(f"unsupported observer {b}")
        statements.append(f"    when {j} return {expression};")
    statements.extend(["assert FALSE;", "return -1;"])
    function = (
        f"integer DecodeSite{site}(bits(32) loaded, integer observed)\n"
        + indent("\n".join(statements), "    ")
    )
    return function, bindings, passages


def read_value(raw, typ, enum_names):
    code = int(raw)
    if typ == "bits":
        if code <= 0:
            raise ValueError(f"invalid bit width/value encoding {code}")
        width = code.bit_length() - 1
        return "bits", f"{width}:{code - (1 << width)}"
    if typ == "boolean":
        if code not in [0, 1]:
            raise ValueError(f"invalid boolean encoding {code}")
        return "bool", str(bool(code)).lower()
    if typ == "integer":
        return "int", str(code)
    if code not in range(len(enum_names[typ])):
        raise ValueError(f"invalid enum encoding for {typ}: {code}")
    return "enum", enum_names[typ][code]


def run(src, asli, prelude, dst, env):
    dst.mkdir(exist_ok=False, parents=True)
    shutil.copyfile(prelude, dst / "prelude.asl")
    words, image_hash = image_words()
    # Use a separate inventory from the Execute validation; only record helpers
    # used here, including the checked release definitions in the shared prelude.
    used = Source(src.xml)
    blocks, enums = support(used)
    for name in ["Zeros", "ZeroExtend", "SignExtend", "UInt"]:
        used.helper("shared/functions/common/" + name)
    pages, readouts = {}, []
    # Use only the earlier per-site page/encoding selection. All operand values
    # come from slicing the loaded bitvector *inside* the historical interpreter.
    with (REPO / "binary_lcm/asl/coverage.csv").open() as f:
        mapped = list(csv.DictReader(f))
    if [int(x["site"]) for x in mapped] != list(range(41)):
        raise ValueError("page selection does not cover 41 ordered sites")
    for site, row in enumerate(mapped):
        page, encoding = row["xml_page"], row["arm_encoding"]
        block, bindings, passages = wrapper(site, page, encoding, src.xml, enums)
        pages[page] = passages
        blocks.append(block)
        readouts.extend((site, j, b) for j, b in enumerate(bindings))
    blocks.append("""integer ObserveSTRTrap(bits(32) loaded)
    try
        return DecodeSite34(loaded, 0);
    catch caught
        when IsUNDEFINED(caught)
            return -101;
        otherwise
            return -102;
""")
    (dst / "decode.asl").write_text("\n\n".join(blocks) + "\n")

    def call(site, j, word):
        return f"DecodeSite{site}('{word:032b}', {j})"

    calls = [call(s, j, words[s]) for s, j, _ in readouts]
    # Perturb Rd at site 0; independently check exactly which effective locals change.
    site_zero = [r for r in readouts if r[0] == 0]
    calls.extend(call(0, j, words[0] ^ 1) for _, j, _ in site_zero)
    # An invalid STR option must take the UNDEFINED arm before producing any readout.
    calls.append(call(34, 0, words[34] ^ (1 << 14)))
    calls.append(f"ObserveSTRTrap('{words[34] ^ (1 << 14):032b}')")
    script = "\n".join(calls) + "\n:q\n"
    (dst / "queries.txt").write_text(script)
    tool_run = command([asli, "decode.asl"], dst, env, script)
    (dst / "asli.log").write_text(tool_run.stdout + tool_run.stderr)
    lines = checked(tool_run, "ASLi decoder").split(BANNER, 1)[-1].splitlines()
    if len(lines) != len(calls):
        raise ValueError(
            f"wrong ASLi decode response count {len(lines)}. See {dst}/asli.log"
        )
    classified, negative = lines.pop(), lines.pop()
    if classified != "-101" or negative.strip() != "Error Value.Throw(_)":
        raise ValueError(f"unexpected STR invalid encoding result {negative}")
    mutated = lines[len(readouts) :]
    differences = {}
    for (_, j, b), value in zip(site_zero, mutated, strict=True):
        before = read_value(lines[j], b.typ, enums)
        after = read_value(value, b.typ, enums)
        if before != after:
            differences[b.name] = [before[1], after[1]]
    if differences != {"Rd": ["5:8", "5:9"], "d": ["8", "9"]}:
        raise ValueError(f"wrong site 0 operand sensitivity {differences}")
    # Only now read the Lean values. No ASLi inputs depend on the Lean driver.
    lr = command(
        ["lean", "-s", "65536", "--run", HERE / "DecodeLocals.lean"], REPO, env
    )
    (dst / "lean.log").write_text(lr.stdout + lr.stderr)
    lean, lean_words = {}, {}
    for line in checked(lr, "Lean DecodeLocals").splitlines():
        parts = line.split("\t")
        if parts[0] == "word":
            lean_words[int(parts[1])] = int(parts[2])
        else:
            mark, site, name, typ, value = parts
            key = (int(site), name)
            if mark != "local" or key in lean:
                raise ValueError(f"invalid Lean row {line}")
            lean[key] = typ, value
    if list(lean_words.values()) != words or list(lean_words) != list(range(41)):
        raise ValueError("the ELF and Lean loaded words differ")
    if set(lean) != {(s, b.name) for s, _, b in readouts}:
        raise ValueError("independent inventory and Lean effective locals differ")
    counts = Counter()
    with (dst / "decode.csv").open("w", newline="") as f:
        writer = csv.writer(f, lineterminator="\n")
        writer.writerow(
            ["site", "word", "page", "origin", "name", "kind", "asli", "lean"]
        )
        for (s, _, b), value in zip(readouts, lines[: len(readouts)], strict=True):
            kind, observed = read_value(value, b.typ, enums)
            expected = lean[s, b.name]
            if (kind, observed) != expected:
                raise ValueError(f"{s} {b}: ASLi {(kind, observed)} vs Lean {expected}")
            writer.writerow(
                [
                    s,
                    f"0x{words[s]:08x}",
                    mapped[s]["xml_page"],
                    b.origin,
                    b.name,
                    kind,
                    observed,
                    expected[1],
                ]
            )
            counts[b.origin] += 1
    report = {
        "status": "finite differential validation",
        "historical_interpreter": ASLI,
        "elf_sha256": image_hash,
        "sites": len(words),
        "pages": len(pages),
        "matched_effective_bindings": len(readouts),
        "by_origin": dict(counts),
        "full_passage_sha256": pages,
        "release_helper_sha256": used.records,
        "observations_sha256": sha(dst / "decode.csv"),
        "raw_asli_log_sha256": sha(dst / "asli.log"),
        "raw_lean_log_sha256": sha(dst / "lean.log"),
        "historical_asli_executable_sha256": sha(asli),
        "queries_sha256": sha(dst / "queries.txt"),
        "generated_asl_sha256": sha(dst / "decode.asl"),
        "controls": {
            "toggle_Rd_bit0_site0": differences,
            "toggle_option_bit1_site34": {
                "raw": negative.strip(),
                "caught_by_IsUNDEFINED": True,
            },
        },
        "scope": "Per-site encoding/page selection reuses the pinned coverage inventory. All fields come from the ELF word and release diagram; all reported locals and STR shared decode come from historical ASLi execution. Effective bindings are checked against a live Lean localsAt replay and frozenEnv equality. The reported rows include unused fields. Source declaration wrappers, bracket spelling, and an uncalled HasArchVersion trap form the adapter boundary.",
    }
    (dst / "decode.json").write_text(json.dumps(report, indent=2) + "\n")
    print(
        f"ASLi Decode/Postdecode: {len(readouts)} effective bindings across {len(words)} actual words agree with Lean; both changed-word controls passed.",
        flush=True,
    )
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ["xml", "out"]:
        parser.add_argument("--" + arg, required=True)
    parser.add_argument("--asli-source")
    parser.add_argument("--z3-lib")
    args = parser.parse_args()
    upstream, interpreter = locate(args.asli_source, "LCM_ASLI_SOURCE", "asli")
    tree(upstream, ASLI)
    source = Source(args.xml)
    env = os.environ.copy()
    lib = args.z3_lib or env.get("LCM_ASLI_Z3LIB")
    if lib:
        env["LD_LIBRARY_PATH"] = str(lib) + os.pathsep + env.get("LD_LIBRARY_PATH", "")
    from tempfile import TemporaryDirectory

    with TemporaryDirectory() as scratch:
        prelude = Path(scratch)
        prepare_prelude(source, upstream, prelude)
        run(source, interpreter, prelude / "prelude.asl", Path(args.out).resolve(), env)

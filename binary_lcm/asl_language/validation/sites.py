"""Every actual Execute passage with its previously kernel-checked Decode locals."""

from pathlib import Path
import csv
import re
from textwrap import indent


def all_sites(source):
    baseline = Path(__file__).resolve().parents[2] / "asl"
    rows = list(csv.DictReader((baseline / "coverage.csv").open()))
    lines = (baseline / "ASL/LocalValues.lean").read_text().splitlines()
    entries = {
        int(m[1]): m[2]
        for line in lines
        if (m := re.match(r"^  \| (\d+) => (.*)", line))
    }
    if set(entries) != set(range(41)) or len(rows) != 41:
        raise ValueError("wrong site inventory")
    prelude = """
enumeration BranchType {BranchType_DIR, BranchType_DIRCALL, BranchType_INDIR, BranchType_INDCALL, BranchType_RET};
enumeration MoveWideOp {MoveWideOp_N, MoveWideOp_Z, MoveWideOp_K};
bits(64) CurrentPC;
bits(64) NextPC;
bits(64) CurrentSP;
bits(2) BTypeNext;
bits(64) PC[]
    return CurrentPC;
BranchTo(bits(64) dest, BranchType kind)
    NextPC = dest;
boolean InGuardedPage
    return FALSE;
bits(64) AuthIA(bits(64) target, bits(64) modifier, boolean flag)
    assert FALSE;
    return target;
bits(64) AuthIB(bits(64) target, bits(64) modifier, boolean flag)
    assert FALSE;
    return target;
"""
    # The original SP accessor stub for STR should fault on its unreachable path.
    # Other site operations include both integer register and SP syntactic arms.
    funcs = []
    for i, row in enumerate(rows):
        code = source.operation(row["xml_page"].removesuffix(".xml"))
        vals = {}
        for match in re.finditer(
            r'\("([^"]+)", \.(num|bits|enum|flag) ([^)]*)\)', entries[i]
        ):
            name, typ, data = match.groups()
            if name in vals or not re.search(r"\b" + re.escape(name) + r"\b", code):
                continue
            if typ == "bits":
                w, n = map(int, data.split())
                t = f"bits({w})"
                v = "'" + format(n, f"0{w}b") + "'"
            elif typ == "num":
                t = "integer"
                v = data
            elif typ == "flag":
                t = "boolean"
                v = data.upper()
            else:
                v = data.strip('"')
                t = {"MemOp": "MemoryOperation"}.get(v.split("_")[0], v.split("_")[0])
            declaration = "" if name == "wback" else "constant "
            vals[name] = declaration + t + " " + name + " = " + v + ";"
        funcs.append(
            f"Site{i}()\n" + indent("\n".join(vals.values()) + "\n" + code, "    ")
        )
    runner = """
integer SiteObservation(integer site, integer seed)
    integer mask = 2^64 - 1;
    for j = 0 to 31
        integer x;
        case seed of
            when 0 x = 0;
            when 1 x = mask;
            when 2 x = (2^63 + 257*j) MOD (2^64);
            when 3 x = (j*0x0102030405060708 + 5) MOD (2^64);
        _R[j] = x[63:0];
    if site == 34 then
        _R[0] = seed[63:0];
        _R[4] = 0x420008[63:0];
    _R[30] = 0x410020[63:0];
    CurrentSP = 0x880008[63:0];
    CurrentPC = (0x400000 + 4*site)[63:0];
    NextPC = CurrentPC + 4;
    integer flags;
    case seed of
        when 0 flags = 0;
        when 1 flags = 15;
        when 2 flags = 3;
        when 3 flags = 10;
    PSTATE.N = flags[3]; PSTATE.Z = flags[2]; PSTATE.C = flags[1]; PSTATE.V = flags[0];
    CapturedSize = 0;
    case site of
"""
    runner += "".join(f"        when {i} Site{i}();\n" for i in range(41))
    runner += """
    integer out = cvt_bits_uint(NextPC);
    for j = 0 to 30
        out = out * 2^64 + cvt_bits_uint(_R[j]);
    out = out * 2^64 + cvt_bits_uint(CurrentSP);
    out = out * 16 + cvt_bits_uint(PSTATE.[N,Z,C,V]);
    if site == 34 then
        assert CapturedSize == 8 && cvt_bits_uint(CapturedAddr) == 0x420008 + 8*seed;
        out = out * 2^64 + cvt_bits_uint(CapturedData);
    else
        assert CapturedSize == 0;
    return out;
"""
    return [prelude] + funcs + [runner]

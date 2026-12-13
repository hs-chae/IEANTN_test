"""Boundary adapter for the 2019 ASLi release. Original text lives only in replay output."""

from pathlib import Path
import re
from textwrap import indent
from xml.etree import ElementTree as ET
import hashlib
import json


def digest(s):
    return hashlib.sha256(s.encode()).hexdigest()


class Source:
    def __init__(self, xml):
        self.xml = Path(xml)
        lock = Path(__file__).resolve().parents[2] / "asl/source/source-lock.json"
        for name, want in json.loads(lock.read_text())["member_sha256"].items():
            if (
                name.endswith(".xml")
                and hashlib.sha256((self.xml / name).read_bytes()).hexdigest() != want
            ):
                raise ValueError(f"wrong release digest for {name}")
        self.tree = ET.parse(self.xml / "shared_pseudocode.xml")
        self.records = {}

    def helper(self, name):
        ps = self.tree.findall(f".//ps[@name='{name}']/pstext")
        if len(ps) != 1:
            raise ValueError(f"expected one source for {name}")
        data = "".join(ps[0].itertext())
        self.records[name] = digest(data)
        return data

    def operation(self, file):
        ps = ET.parse(self.xml / (file + ".xml")).findall(
            ".//ps[@secttype='Operation']/pstext"
        )
        if len(ps) != 1:
            raise ValueError(f"expected one Execute for {file}")
        data = "".join(ps[0].itertext())
        self.records[file + ".xml/Execute"] = digest(data)
        return data


def slices(text):
    # ASLi's Ott grammar spells slices and grouped fields with brackets.
    # Translate only explicit slice sites adjacent to an identifier or ')' and
    # single-line contents. Relational < and > are left intact.
    return re.sub(r"(?<=[\w.)\]])<([\w+:, -]+)>", r"[\1]", text)


def body(s):
    return indent(s.strip(), "    ") + "\n"


def prepare_prelude(source, upstream, dst, mutant=None):
    common = "shared/functions/common/"
    pre = (upstream / "prelude.asl").read_text()
    # Preserve primitive names and operator bindings; replace complete executable
    # source definitions of the same names rather than allowing prelude shortcuts.
    names = ["Zeros", "IsZero", "SignExtend", "ZeroExtend", "RoundTowardsZero"]
    for n in names + ["UInt", "SInt"]:
        sourcepath = common + n
        replacement = source.helper(sourcepath)
        if n == "SInt" and mutant == "signed":
            assert replacement.count("result - 2^N") == 1
            replacement = replacement.replace("result - 2^N", "result + 2^N")
        # Remove original prelude overloads; prelude accepts explicit-width UInt/SInt
        # as well. They are unused by the production passages and kept as native ports.
        pos = []
        for m in re.finditer(
            r"^([^/\s][^\n]*? " + n + r"\([^\n]*\))\n(?:[ \t]+[^\n]*\n)+", pre, re.M
        ):
            if n in ["UInt", "SInt"] and "(integer N," in m[1]:
                continue
            pos.append((m.start(), m.end()))
        if not pos:
            raise ValueError(n)
        for i, (a, b) in reversed(list(enumerate(pos))):
            pre = (
                pre[:a]
                + (
                    slices(replacement) + "\n"
                    if i == 0 and n != "RoundTowardsZero"
                    else ""
                )
                + pre[b:]
            )
    (dst / "prelude.asl").write_text(pre)


def prepare(source, upstream, dst, mutant=None):
    common = "shared/functions/common/"

    def H(n):
        return source.helper(common + n)

    def xml(name):
        return source.operation(name)

    prepare_prelude(source, upstream, dst, mutant)
    carry = source.helper("shared/functions/integer/AddWithCarry")
    if mutant == "carry":
        assert carry.count("UInt(x) + UInt(y)") == 1
        carry = carry.replace("UInt(x) + UInt(y)", "UInt(x) - UInt(y)")
    if mutant == "binding":
        assert carry.count("SInt(x) + SInt(y)") == 1
        carry = carry.replace("SInt(x) + SInt(y)", "UInt(x) + UInt(y)")
    # Optional family diagnostics share the historical interpreter's strict TC.
    pieces = [
        H("RoundTowardsZero"),
        carry,
        H("Int"),
        H("Min"),
        H("Extend"),
        H("IsZeroBit"),
        """
type ProcessorFlags is (bit N, bit Z, bit C, bit V)
ProcessorFlags PSTATE;
array bits(64) _R[0..31];
enumeration LogicalOp {LogicalOp_AND, LogicalOp_ORR, LogicalOp_EOR};
enumeration ShiftType {ShiftType_LSL, ShiftType_LSR, ShiftType_ASR, ShiftType_ROR};
enumeration ExtendType {ExtendType_SXTB, ExtendType_SXTH, ExtendType_SXTW, ExtendType_SXTX, ExtendType_UXTB, ExtendType_UXTH, ExtendType_UXTW, ExtendType_UXTX};
""",
        source.helper("aarch64/functions/registers/X"),
        source.helper("shared/functions/system/ConditionHolds"),
        H("LSL_C"),
        H("LSL"),
        H("LSR_C"),
        H("LSR"),
        H("ASR_C"),
        H("ASR"),
        H("ROR_C"),
        H("ROR"),
        source.helper("aarch64/instrs/integer/shiftreg/ShiftReg"),
        source.helper("aarch64/instrs/extendreg/ExtendReg"),
        """
integer CarryObservation(bits(N) x, bits(N) y, bit c)
    bits(N) val;
    bits(4) flags;
    (val, flags) = AddWithCarry(x, y, c);
    return cvt_bits_uint(val) * 16 + cvt_bits_uint(flags);
integer TestCondition(bits(4) f, bits(4) cond)
    PSTATE.N = f[3];
    PSTATE.Z = f[2];
    PSTATE.C = f[1];
    PSTATE.V = f[0];
    return if ConditionHolds(cond) then 1 else 0;
integer RegObservation(integer r, bits(W) v)
    _R[r] = '1010101010101010101010101010101010101010101010101010101010101010';
    X[r] = v;
    bits(64) observed = X[r];
    return cvt_bits_uint(observed) * 2^64 + cvt_bits_uint(_R[r]);
integer ShiftObservation(bits(64) v)
    _R[0] = v;
    bits(64) result = ShiftReg(0, ShiftType_LSL, 0);
    return cvt_bits_uint(result);
OrrOperation()
    constant integer n = 31;
    constant integer m = 0;
    constant integer d = 8;
    constant integer datasize = 64;
    constant boolean invert = FALSE;
    constant boolean setflags = FALSE;
    constant LogicalOp op = LogicalOp_ORR;
    constant ShiftType shift_type = ShiftType_LSL;
    constant integer shift_amount = 0;
""".rstrip()
        + "\n"
        + body(xml("orr_log_shift")),
        """
integer OrrObservation(bits(64) x)
    _R[0] = x;
    _R[8] = NOT(x);
    OrrOperation();
    return cvt_bits_uint(_R[8]);
DivOperation()
    constant integer n = 11;
    constant integer m = 12;
    constant integer d = 13;
    constant integer datasize = 64;
    constant boolean unsigned = TRUE;
""".rstrip()
        + "\n"
        + body(xml("udiv")),
        """
integer DivObservation(bits(64) a, bits(64) b)
    _R[11] = a;
    _R[12] = b;
    _R[13] = NOT(a);
    DivOperation();
    return cvt_bits_uint(_R[13]);
""",
    ]
    from sites import all_sites

    pieces += store_harness(source)
    pieces += all_sites(source)
    (dst / "workload.asl").write_text(
        "\n\n".join(slices(p.strip("\n")) for p in pieces) + "\n"
    )
    return source.records


def store_harness(source):
    return [
        """
enumeration MemoryOperation {MemOp_LOAD, MemOp_STORE, MemOp_PREFETCH};
enumeration AccType {AccType_NORMAL};
enumeration UnpredTag {Unpredictable_WBOVERLAPLD, Unpredictable_WBOVERLAPST};
enumeration Constraint {Constraint_NONE, Constraint_UNKNOWN, Constraint_UNDEF, Constraint_WBSUPPRESS, Constraint_NOP};
bits(64) CapturedAddr;
bits(64) CapturedData;
integer CapturedSize;
boolean HaveMTEExt()
    return FALSE;
SetTagCheckedInstruction(boolean b)
    assert FALSE;
Constraint ConstrainUnpredictable(UnpredTag t)
    assert FALSE;
    return Constraint_UNDEF;
EndOfInstruction()
    assert FALSE;
CheckSPAlignment()
    assert FALSE;
bits(64) SP[]
    assert FALSE;
    return Zeros(64);
SP[] = bits(64) v
    assert FALSE;
bits(n*8) Mem[bits(64) addr, integer n, AccType a]
    assert FALSE;
    return Zeros(n*8);
Mem[bits(64) addr, integer n, AccType a] = bits(n*8) v
    assert n == 8;
    CapturedAddr = addr;
    CapturedSize = n;
    CapturedData = ZeroExtend(v,64);
Prefetch(bits(64) a, bits(5) t)
    assert FALSE;
StoreOperation()
    constant integer m = 0;
    constant integer n = 4;
    constant integer t = 11;
    constant integer datasize = 64;
    constant integer regsize = 64;
    constant integer shift = 3;
    constant ExtendType extend_type = ExtendType_UXTX;
    constant MemoryOperation memop = MemOp_STORE;
    constant AccType acctype = AccType_NORMAL;
    constant boolean tag_checked = FALSE;
    constant boolean postindex = FALSE;
    constant boolean signed = FALSE;
    boolean wback = FALSE;
""".rstrip()
        + "\n"
        + body(source.operation("str_reg_gen")),
        """
integer StoreObservation(integer slot, bits(64) v, integer j)
    _R[0] = slot[63:0];
    _R[4] = 0x420008[63:0];
    _R[11] = v;
    CapturedSize = 0;
    StoreOperation();
    assert CapturedSize == 8 && cvt_bits_uint(CapturedAddr) == 0x420008 + 8*slot;
    return cvt_bits_uint(CapturedData[8*j+:8]);
""",
    ]

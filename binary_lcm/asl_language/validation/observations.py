"""Inputs and serializations shared by two independent executable producers."""

from dataclasses import dataclass
from itertools import product


@dataclass(frozen=True)
class Case:
    label: str
    historical: str
    lean: str


def literal(width, value):
    return "'" + format(value % (1 << width), f"0{width}b") + "'"


def cases():
    result = []

    def add(label, hist, lean):
        result.append(Case(label, hist, lean))

    maximum = 2**64 - 1
    for w, ns in [
        (1, [0, 1]),
        (8, [0, 1, 127, 128, 255]),
        (32, [2**31, 2**32 - 1]),
        (64, [0, 1, 2**63 - 1, 2**63, maximum, 0x8000000100000002]),
    ]:
        for n in ns:
            for key in ["uint", "sint"]:
                fn = "UInt" if key == "uint" else "SInt"
                add(
                    f"{key}/{w}/{n}",
                    f"{fn}({literal(w, n)})",
                    f"reader .{key} {w - 1} {n}",
                )
    for w in [8, 64]:
        top = 2 ** (w - 1)
        m = 2**w - 1
        for n, k, c in [
            (0, 0, 0),
            (0, 0, 1),
            (m, 0, 1),
            (m, 1, 0),
            (top - 1, 0, 1),
            (top - 1, 1, 0),
            (top, top, 0),
            (top, top, 1),
            (1, m, 1),
            (0x55, 0x33, 1),
        ]:
            add(
                f"carry/{w}/{n}/{k}/{c}",
                f"CarryObservation({literal(w, n)},{literal(w, k)},{literal(1, c)})",
                f"carry {w - 1} {n} {k} {str(bool(c)).lower()}",
            )
    for flags, code in product(range(16), repeat=2):
        add(
            f"cond/{flags}/{code}",
            f"TestCondition({literal(4, flags)},{literal(4, code)})",
            f"condition {flags} {code}",
        )
    for signed, w, k, n in [
        (s, w, k, n)
        for s in (False, True)
        for w, k in [(1, 64), (8, 32), (32, 64), (64, 64)]
        for n in dict.fromkeys((0, 2 ** (w - 1), 2**w - 1))
    ]:
        fn = "SignExtend" if signed else "ZeroExtend"
        add(
            f"{fn}/{w}/{k}/{n}",
            f"cvt_bits_uint({fn}({literal(w, n)},{k}))",
            f'extend "{fn}" {w} {n} {k}',
        )
    for a, b in [(0, 1), (7, 3), (7, -3), (-7, 3), (-7, -3), (2**64 - 1, 7)]:
        add(
            f"round/{a}/{b}",
            f"RoundTowardsZero(Real({a}) / Real({b}))",
            f"rounded ({a}) ({b})",
        )
    for n in [0, 1, 31]:
        for w in [32, 64]:
            for v in [0, 0xABCDEF0176543210 & (2**w - 1), 2**w - 1]:
                add(
                    f"reg/{n}/{w}/{v}",
                    f"RegObservation({n},{literal(w, v)})",
                    f"registers {n} {w} {v}",
                )
    for n in [0, 1, 2**63, maximum]:
        add(f"shift/{n}", f"ShiftObservation({literal(64, n)})", f"shift {n}")
        add(f"orr/site0/{n}", f"OrrObservation({literal(64, n)})", f"orr {n}")
    for a, b in [
        (0, 0),
        (maximum, 0),
        (0, 1),
        (maximum, 1),
        (maximum, 7),
        (2**63, 2**32 + 1),
        (22, 7),
    ]:
        add(
            f"udiv/site25/{a}/{b}",
            f"DivObservation({literal(64, a)}, {literal(64, b)})",
            f"divide {a} {b}",
        )
    for n in [0, 1, 511]:
        for v in [0, 0x010203047F80FEFF, maximum]:
            for i in range(8):
                add(
                    f"str/byte/{n}/{v}/{i}",
                    f"StoreObservation({n}, {literal(64, v)}, {i})",
                    f"store {n} {v} {i}",
                )
    for i in range(41):
        for seed in range(4):
            add(
                f"site/{i}/{seed}",
                f"SiteObservation({i},{seed})",
                f"siteState {i} {seed}",
            )
    return result

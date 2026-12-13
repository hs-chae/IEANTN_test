#!/usr/bin/env python3
"""Compress a QEMU CPU trace into untrusted proof-search hints.

Only block boundaries and register observations are retained. Replay.lean
checks the instruction path independently of QEMU, including every divisor.
"""
import argparse
from pathlib import Path
import re

BASE, RETURN = 0x400000, 0x410020
REGISTER = re.compile(rb"X(\d\d)=([0-9A-Fa-f]+)")
LIVE = [0, 1, 2, 3, 4, 8, 9, 10, 11, 12, 13]
EDGE = [21, 22, 23, 24, 25, 26, 27]


def compress(pcs):
    actions = []
    i = 0
    while i < len(pcs):
        is_edge = pcs[i:i+7] == EDGE and i+7 < len(pcs) and pcs[i+7] == 21
        tag, width = ("divisorEdges", 7) if is_edge else ("instructions", 1)
        if actions and actions[-1][0] == tag:
            actions[-1][1] += 1
        else:
            actions.append([tag, 1])
        i += width
    return actions


def hints(path):
    """Each chunk runs to the top of the next outer loop or to the caller."""
    states, chunks, pcs = [], [], []
    with path.open("rb") as f:
        for line in f:
            if not line.startswith(b" PC="):
                continue
            address = int(line.split()[0][3:], 16)
            if not (BASE <= address <= BASE + 4*40 or address == RETURN):
                continue
            pc = 41 if address == RETURN else (address-BASE)//4
            if not states or pc == 41 or (pc == 8 and 34 in pcs):
                regs = dict((int(i), int(x, 16)) for i, x in REGISTER.findall(line))
                for extra in f:
                    regs.update((int(i), int(x, 16)) for i, x in REGISTER.findall(extra))
                    if extra.startswith(b"PSTATE="):
                        flags = extra.split()[1]
                        break
                if pcs:
                    chunks.append(compress(pcs))
                states.append([pc, *(regs[i] for i in LIVE), b"C" in flags, b"Z" in flags])
                pcs = []
            if pc == 41:
                break
            pcs.append(pc)
    if len(chunks) != 454 or len(states) != 455 or states[-1][0] != 41:
        raise ValueError("trace missing entry, stores or return")
    return states, chunks


HEADER = """/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: IEANTN contributors
-/
"""


def state_expr(state):
    return "⟨" + ",".join(str(v).lower() for v in state) + "⟩"


def generate(trace, target):
    states, chunks = hints(trace)
    directory = target / "BinaryLCM/Hints"
    directory.mkdir(parents=True, exist_ok=True)
    group = 8
    total = len(chunks)
    common = HEADER + "import BinaryLCM.Replay\n\nnamespace BinaryLCM.Hints\n\n"
    common += "\n".join(f"def s{i} : Fast := {state_expr(state)}" for i, state in enumerate(states))
    writes = [(0x420008+i*8, states[i+1][9]) for i in range(total)]
    common += "\n\n" + "\n".join(f"def w{i} : Store := ({a},{p})" for i,(a,p) in enumerate(writes))
    common += "\n\nend BinaryLCM.Hints\n"
    (directory / "States.lean").write_text(common)
    groups = []
    for k in range(0,total,group):
        end = min(k+group,total)
        group_name = f"Block{k//group:02d}"
        groups.append((group_name,k,end))
        text = [HEADER + "import BinaryLCM.Hints.States\n\nnamespace BinaryLCM.Hints\n",
                "set_option maxRecDepth 65536\nset_option maxHeartbeats 20000000\n"]
        for i in range(k,end):
            acts = ", ".join(f".{kind} {n}" for kind,n in chunks[i])
            text += [f"theorem trace{i} : Trace s{i} [w{i}] s{i+1} :=",
                     f"  replay_sound (as := [{acts}]) (by decide +kernel)\n"]
        text += ["end BinaryLCM.Hints\n"]
        (directory / f"{group_name}.lean").write_text("\n".join(text))
    # A balanced proof tree avoids 454-deep append expressions during elaboration.
    text = [HEADER + "\n".join(f"import BinaryLCM.Hints.{g}" for g,_,_ in groups),
            "\nnamespace BinaryLCM.Hints\n"]
    def join(lo,hi):
        if hi-lo == 1:
            return f"[w{lo}]", f"trace{lo}"
        mid = (lo+hi)//2
        ls,lp = join(lo,mid)
        rs,rp = join(mid,hi)
        name = f"stores{lo}to{hi}"
        text.extend([f"def {name} : List Store := {ls} ++ {rs}",
                     f"theorem run{lo}to{hi} : Trace s{lo} {name} s{hi} := {lp}.append {rp}"])
        return name,f"run{lo}to{hi}"
    seg, proof = join(0,total)
    # Suffix beginning at the second outer iteration, for arbitrary caller scratch.
    def suffix(lo,hi):
        if lo == 1:
            return (f"[w{lo}]", f"trace{lo}") if hi-lo==1 else (f"stores{lo}to{hi}",f"run{lo}to{hi}")
        mid = (lo+hi)//2
        if mid == 1:
            return suffix(1,hi)
        ls,lp = suffix(lo,mid)
        rs,rp = (f"[w{mid}]", f"trace{mid}") if hi-mid==1 else (f"stores{mid}to{hi}",f"run{mid}to{hi}")
        return f"({ls} ++ {rs})",f"({lp}.append {rp})"
    ss,sp = suffix(0,total)
    text += [f"def remainingStores : List Store := {ss}",
             f"theorem afterFirst : Trace s1 remainingStores s{total} := {sp}"]
    text += [f"\ndef stores := {seg}\ndef returned := s{total}\n",
             f"theorem fixed_trace : Trace Fast.initial stores returned := {proof}",
             "\nend BinaryLCM.Hints\n"]
    (directory.parent / "FixedTrace.lean").write_text("\n".join(text))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cpu_trace", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    generate(args.cpu_trace, args.output)

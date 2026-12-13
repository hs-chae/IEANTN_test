#!/usr/bin/env python3
"""Run upstream legacy ASLi, ASLRef's ASL0 front end, and the baseline Lean observations."""

import argparse
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from observations import cases, literal
from historical import Source, prepare, body

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
HERD = "6ec92b062e4fccd1e38317fe87ac90fc92fdab6b"
ASLI = "5565e7c78abb72a317940aafdd18b6be845b6640"
BANNER = "Type :? for help\n"


def command(args, cwd, env, stdin=None):
    return subprocess.run(
        list(map(str, args)),
        cwd=cwd,
        env=env,
        input=stdin,
        capture_output=True,
        text=True,
        timeout=900,
    )


def checked(run, label):
    if run.returncode:
        raise RuntimeError(
            f"{label} exited {run.returncode}:\n{run.stderr[-2000:]}\n{run.stdout[-1000:]}"
        )
    return run.stdout


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def tree(path, pin):
    head = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=path, text=True
    ).strip()
    if head != pin:
        raise ValueError(f"{path} must be checked out at {pin}")
    subprocess.run(["git", "diff", "--quiet", pin, "--"], cwd=path, check=True)
    return pin


def locate(path, env, relative):
    selected = path or os.environ.get(env)
    if not selected:
        raise ValueError(f"set {env} to the pinned checkout; see validation/README.md")
    checkout = Path(selected).resolve()
    return checkout, checkout / relative


def lean_driver(selection, directory):
    file = directory / "Driver.lean"
    src = (
        (HERE / "Observations.lean").read_text()
        + """
open BinaryLCM.LanguageValidation
def emit (label : String) (v : Option Int) : IO Unit := do
  let some i := v | throw (IO.userError label)
  IO.println s!"{label} {i}"
"""
    )
    for j in range(0, len(selection), 24):
        src += f"\ndef block{j} : IO Unit := do\n"
        src += "".join(
            f'  emit "{x.label}" ({x.lean})\n' for x in selection[j : j + 24]
        )
    src += "\ndef main : IO Unit := do\n"
    src += "".join(f"  block{j}\n" for j in range(0, len(selection), 24))
    src += '  emit "invalid-width" (some (Platform.writeRegister blank 1 8 1).isNone.toNat)\n'
    file.write_text(src)
    return file


def legacy(runbin, directory, env, selection, expected_errors=()):
    run = command(
        [runbin, "workload.asl"],
        directory,
        env,
        "\n".join(c.historical for c in selection) + "\n:q\n",
    )
    data = checked(run, "ASLi")
    (directory / "asli.log").write_text(data + run.stderr)
    out = data.split(BANNER, 1)[-1].splitlines()
    if len(out) != len(selection):
        raise ValueError(f"unexpected ASLi observations; see {directory}/asli.log")
    result = {}
    for c, v in zip(selection, out):
        if c.label in expected_errors:
            if not v.endswith("Evaluation error: getFun eq_enum.0"):
                raise ValueError(
                    f"expected historical equality error at {c.label}: {v}"
                )
            result[c.label] = None
        else:
            if not re.fullmatch(r"-?\d+", v):
                raise ValueError(f"unexpected ASLi observation {c.label}: {v}")
            result[c.label] = int(v)
    return result


def probes(source, aslref, directory, env, positive, asli, base, lean_invalid):
    ref = directory / "aslref"
    ref.mkdir()

    def execute(name, v0, main, extra=(), status=0, contains=None):
        path = ref / (name + ".asl")
        path.write_text(v0.rstrip() + "\n")
        app = ref / (name + "-main.asl")
        app.write_text(main.rstrip() + "\n")
        result = command([aslref, *extra, "-0", path.name, app.name], ref, env)
        (ref / (name + ".log")).write_text(result.stdout + result.stderr)
        if (result.returncode == 0) != (status == 0) or (
            contains and contains not in result.stdout + result.stderr
        ):
            raise RuntimeError(
                f"{name} gave unexpected response ({result.returncode}), see {ref}/{name}.log"
            )
        return result.stdout.strip()

    main = ["func main() => integer", "begin"]
    carrycases = [(c, v) for c, v in positive.items() if c.startswith("carry/")]
    carry = source.helper("shared/functions/integer/AddWithCarry")
    for i, (label, _) in enumerate(carrycases):
        _, w, x, y, b = label.split("/")
        main.append(
            f"  let (v{i}, f{i}) = AddWithCarry{{{w}}}({literal(int(w), int(x))}, {literal(int(w), int(y))}, {literal(1, int(b))});"
        )
        main.append(f"  println(UInt{{{w}}}(v{i}) * 16 + UInt{{4}}(f{i}));")
    main += ["  return 0;", "end;"]
    r = execute("official-add-native-readers", carry, "\n".join(main))
    if list(map(int, r.splitlines())) != [v for _, v in carrycases]:
        raise ValueError("strict ASLRef carry outputs mismatch")
    uint = source.helper("shared/functions/common/UInt")
    tiny = "func main() => integer\nbegin\n  println(UInt{8}('00000001'));\n  return 0;\nend;"
    execute("original-uint-strict", uint, tiny, ["--no-stdlib"], 1, "TE_TSF")
    wrong = execute(
        "original-uint-permissive", uint, tiny, ["--no-stdlib", "--no-type-check"]
    )
    if wrong != "2":
        raise ValueError(f"unexpected ASLRef caret outcome {wrong!r}")
    typed = execute(
        "original-uint-typed",
        uint,
        tiny,
        ["--no-stdlib", "--no-type-check", "--print-typed"],
    )
    if "result + (2 + i)" not in typed:
        raise ValueError("typed parser diagnostic changed")
    support = """enumeration LogicalOp { LogicalOp_AND, LogicalOp_ORR, LogicalOp_EOR };
enumeration ShiftType { ShiftType_LSL };
type ProcessorFlags is (bit N, bit Z, bit C, bit V)
ProcessorFlags PSTATE;
bits(64) INPUT;
bits(64) OUTPUT;
bits(64) X[integer n]
    return if n == 31 then Zeros(64) else INPUT;
X[integer n] = bits(64) v
    OUTPUT = v;
bits(64) ShiftReg(integer m, ShiftType st, integer k)
    assert m == 0 && st == ShiftType_LSL && k == 0;
    return INPUT;
"""
    helper = source.helper("shared/functions/common/IsZeroBit")
    prefix = (
        support
        + "\n"
        + helper
        + """
OrrOperation()
    constant integer n = 31;
    constant integer m = 0;
    constant integer d = 8;
    constant datasize = 64;
    constant boolean invert = FALSE;
    constant boolean setflags = FALSE;
    constant LogicalOp op = LogicalOp_ORR;
    constant ShiftType shift_type = ShiftType_LSL;
    constant integer shift_amount = 0;
"""
    )
    raw = body(source.operation("orr_log_shift"))
    main = f"func main() => integer\nbegin\n  INPUT = {literal(64, 1234)};\n  OrrOperation();\n  println(UInt{{64}}(OUTPUT));\n  return 0;\nend;"
    execute("orr-raw", prefix + raw, main, (), 1, "Undefined identifier: 'result'")
    val = execute("orr-declared", prefix + "    bits(64) result;\n" + raw, main)
    if val != "1234":
        raise ValueError(f"ORR declaration probe gave {val}")
    # The earlier grammar itself rejects modern grouped field/slice spelling.
    # The separate bracket-spelling control is the unmodified histogram above.
    oracle = command(
        [asli, "workload.asl"], base, env, f"OrrObservation({literal(64, 1234)})\n:q\n"
    )
    if checked(oracle, "historical ORR").split(BANNER)[-1].strip() != "1234":
        raise ValueError("historical ORR mismatch")
    hist = base / "raw-punctuation.asl"
    hist.write_text(
        (base / "workload.asl")
        .read_text()
        .replace("PSTATE.[N,Z,C,V]", "PSTATE.<N,Z,C,V>", 1)
    )
    result = command([asli, hist.name], base, env, ":q\n")
    if "Parser error" not in result.stdout or result.returncode == 0:
        raise ValueError("expected raw ASLi grammar rejection")
    (base / "raw-punctuation.log").write_text(result.stdout + result.stderr)
    result = command([asli, "workload.asl"], base, env, "X[1] = '00000001';\n:q\n")
    if "Evaluation error: assertion failure" not in result.stdout or lean_invalid != 1:
        raise RuntimeError(
            f"expected ASLi write-width assertion to match Lean failure: {result.stdout[-250:]}"
        )
    (base / "invalid-register-width.log").write_text(result.stdout + result.stderr)
    grouped = """type ProcessorFlags is (bit N, bit Z, bit C, bit V)
ProcessorFlags PSTATE;
integer Witness(bits(4) x)
    PSTATE.<N,Z,C,V> = x;
    return 8*UInt(PSTATE.N) + 4*UInt(PSTATE.Z) + 2*UInt(PSTATE.C) + UInt(PSTATE.V);
"""
    probe_main = (
        "func main() => integer\nbegin\n"
        + "".join(f"  println(Witness({literal(4, n)}));\n" for n in range(16))
        + "  return 0;\nend;"
    )
    flags = execute("flag-assignment", grouped, probe_main)
    if list(map(int, flags.splitlines())) != list(range(16)):
        raise ValueError("ASLRef grouped flags differ")
    (base / "grouped-fields.asl").write_text(
        grouped.replace("PSTATE.<N,Z,C,V>", "PSTATE.[N,Z,C,V]")
    )
    nativegroup = command(
        [asli, "grouped-fields.asl"],
        base,
        env,
        "".join(f"Witness({literal(4, n)})\n" for n in range(16)) + ":q\n",
    )
    groupvals = list(
        map(
            int,
            checked(nativegroup, "ASLi grouped fields").split(BANNER)[-1].splitlines(),
        )
    )
    if groupvals != [int(format(n, "04b")[::-1], 2) for n in range(16)]:
        raise ValueError("unexpected ASLi grouped field fixture")
    (base / "grouped-fields.log").write_text(nativegroup.stdout + nativegroup.stderr)
    # Native boolean equality port for every boolean input.
    bs = ["TRUE", "FALSE"]
    comp = command(
        [asli, "workload.asl"],
        base,
        env,
        "".join(f"eq_bool({x},{y})\n" for x in bs for y in bs) + ":q\n",
    )
    if checked(comp, "native bool equality").split(BANNER)[-1].splitlines() != [
        "TRUE",
        "FALSE",
        "FALSE",
        "TRUE",
    ]:
        raise ValueError("invalid eq_bool adapter")
    return dict(
        strict_carry_tests=len(carrycases),
        strict_carry_helper="original AddWithCarry; stock ASLRef standard integer readers",
        strict_original_uint="TE_TSF",
        permissive_uint_one=2,
        historical_uint_one=1,
        typed_expression="result + (2 + i)",
        strict_raw_orr="TE_UI: Undefined identifier result",
        strict_orr_added_declaration=1234,
        historical_orr_bracket_spelling=1234,
        historical_raw_multifield="Parser error",
        invalid_register_width="both reject",
        aslref_grouped_fields=list(range(16)),
        asli_grouped_fields=groupvals,
    )


def verify(opts):
    t0 = time.monotonic()
    dst = Path(opts.out).resolve()
    dst.mkdir(exist_ok=True, parents=True)
    if any(dst.iterdir()):
        raise ValueError(f"choose empty validation directory: {dst}")
    src = Source(Path(opts.xml).resolve())
    if not (opts.herd or os.environ.get("LCM_HERDTOOLS_SOURCE")) or not (
        opts.asli_source or os.environ.get("LCM_ASLI_SOURCE")
    ):
        from bootstrap import bootstrap

        h, a, z = bootstrap(
            opts.tool_cache or Path.home() / ".cache" / "ieantn-lcm-asl-tools"
        )
        opts.herd = opts.herd or os.environ.get("LCM_HERDTOOLS_SOURCE") or h
        opts.asli_source = opts.asli_source or os.environ.get("LCM_ASLI_SOURCE") or a
        opts.z3_lib = opts.z3_lib or z
    herd, aslref = locate(
        opts.herd, "LCM_HERDTOOLS_SOURCE", "asllib/_build/default/aslref.exe"
    )
    hsrc, asli = locate(opts.asli_source, "LCM_ASLI_SOURCE", "asli")
    if opts.aslref:
        aslref = Path(opts.aslref).resolve()
    if opts.asli:
        asli = Path(opts.asli).resolve()
    tree(herd, HERD)
    tree(hsrc, ASLI)
    env = os.environ.copy()
    z3 = opts.z3_lib or env.get("LCM_ASLI_Z3LIB")
    if z3:
        env["LD_LIBRARY_PATH"] = str(z3) + os.pathsep + env.get("LD_LIBRARY_PATH", "")
    print("Generating actual language observations", flush=True)
    selection = cases()
    drv = lean_driver(selection, dst)
    lr = command(["lean", "-s", "65536", "--run", drv], REPO, env)
    (dst / "lean.log").write_text(lr.stdout + lr.stderr)
    outputs = {
        k: int(v) for k, v in (s.split() for s in checked(lr, "Lean").splitlines())
    }
    invalid = outputs.pop("invalid-width")
    if list(outputs) != [c.label for c in selection]:
        raise ValueError("Lean observation inventory differs")
    base = dst / "official"
    base.mkdir()
    prepare(src, hsrc, base)
    # The 2019 prelude supplies eq_bool but leaves its operator declaration commented.
    # The automatic enum equality dispatch fails on the interpreter's VBool constructor.
    # Keep every original failure, then exercise the explicitly typed equality on only these rows.
    eq_rows = [
        c for c in selection if c.label.startswith(("site/4/", "site/10/", "site/23/"))
    ]
    failures = [c.label for c in eq_rows]
    positive = legacy(asli, base, env, selection, failures)
    raw_results = positive.copy()
    flag_sites = {1, 8, 12, 16, 18, 26, 30, 33, 37}
    flag_rows = [
        c
        for c in selection
        if c.label.startswith("site/") and int(c.label.split("/")[1]) in flag_sites
    ]
    reversing = []
    for c in flag_rows:
        k = c.label
        observed = positive[k]
        intended = outputs[k]
        if observed // 16 != intended // 16 or observed % 16 != int(
            format(intended % 16, "04b")[::-1], 2
        ):
            raise ValueError(f"flag order does not account for {k}")
        if observed != intended:
            reversing.append(k)
    if len(reversing) != 21:
        raise ValueError("unexpected discriminating NZCV count")
    adapted = dst / "boolean-equality-and-nzcv"
    adapted.mkdir()
    prepare(src, hsrc, adapted)
    work = adapted / "workload.asl"
    original = work.read_text()
    if original.count("if IsZero(operand1) == iszero then") != 3:
        raise ValueError("expected three CBZ operations")
    repaired = original.replace(
        "if IsZero(operand1) == iszero then",
        "if eq_bool(IsZero(operand1), iszero) then",
    )
    replacement = "PSTATE.N = nzcv[3]; PSTATE.Z = nzcv[2]; PSTATE.C = nzcv[1]; PSTATE.V = nzcv[0];"
    work.write_text(repaired.replace("PSTATE.[N,Z,C,V] = nzcv;", replacement))
    positive.update(legacy(asli, adapted, env, eq_rows + flag_rows))
    diff = {k for k in outputs if outputs[k] != positive[k]}
    if diff:
        raise ValueError(f"ASLi/Lean disagreement {sorted(diff)}; inspect raw output")
    with (dst / "observations.csv").open("w") as fp:
        w = csv.writer(fp, lineterminator="\n")
        w.writerow(
            [
                "observation",
                "lean",
                "original_asli",
                "original_status",
                "after_explicit_adapters",
            ]
        )
        w.writerows(
            (
                k,
                v,
                raw_results[k],
                "getFun eq_enum.0"
                if k in failures
                else ("reversed NZCV" if k in reversing else "matched"),
                positive[k],
            )
            for k, v in outputs.items()
        )
    controls = {}
    mutant_rows = []
    for mut in ["carry", "signed", "binding"]:
        directory = dst / mut
        directory.mkdir()
        prepare(src, hsrc, directory, mut)
        # Cases are fixed in advance. Retain both changed and unchanged outcomes.
        chosen = [c for c in selection if c.label.split("/")[0] in ("carry", "sint")]
        changed = legacy(asli, directory, env, chosen)
        different = [k for k in changed if changed[k] != positive[k]]
        mutant_rows.extend((mut, k, positive[k], v) for k, v in changed.items())
        if not different:
            raise ValueError(f"{mut} mutation failed to change an observation")
        controls[mut] = dict(
            total=len(chosen),
            disagreements=len(different),
            first=different[0],
            original=positive[different[0]],
            changed=changed[different[0]],
        )
    with (dst / "mutants.csv").open("w") as fp:
        w = csv.writer(fp, lineterminator="\n")
        w.writerow(["change", "observation", "original", "changed"])
        w.writerows(mutant_rows)
    print("Checking ASLRef raw source, scope and dialect controls", flush=True)
    probe = probes(src, aslref, dst, env, positive, asli, base, invalid)
    evidence = dict(
        asli_revision=ASLI,
        asli_sha256=sha(asli),
        aslref_revision=HERD,
        aslref_sha256=sha(aslref),
        lean=checked(command(["lean", "--version"], REPO, env), "lean version").strip(),
        observations=len(outputs),
        counts_by_family={
            k: sum(s.startswith(k + "/") for s in outputs)
            for k in sorted({v.split("/")[0] for v in outputs})
        },
        disagreements_after_adapters=0,
        unadapted_boolean_dispatch_failures=failures,
        unadapted_nzcv_mismatches=reversing,
        matched_before_boolean_and_nzcv_adapters=len(outputs)
        - len(failures)
        - len(reversing),
        official_input_passages=src.records,
        semantic_mutants=controls,
        frontend_probes=probe,
        elapsed_seconds=round(time.monotonic() - t0, 3),
    )
    (dst / "validation.json").write_text(json.dumps(evidence, indent=2) + "\n")
    print(
        f"{len(outputs)} observations. Original ASLi: {len(failures)} Boolean exceptions, {len(reversing)} reversed NZCV values. Explicit adapters match Lean. ASLRef dialect probes passed."
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for key in ["xml", "out"]:
        p.add_argument("--" + key, required=True)
    for key in ["herd", "asli-source", "aslref", "asli", "z3-lib", "tool-cache"]:
        p.add_argument("--" + key)
    verify(p.parse_args())

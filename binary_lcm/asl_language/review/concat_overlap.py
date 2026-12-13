"""Check the two premises and dynamic-exception lifting at both document versions."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

EAC1 = '66820445b78246a5c3672c798b8297dd612d1687'
DEV = '6ec92b062e4fccd1e38317fe87ac90fc92fdab6b'


def source(root, rev, name):
    return subprocess.check_output(['git', '-C', root, 'show', f'{rev}:{name}'], text=True)


def check(source_text, pattern, begin=0):
    match = re.search(pattern, source_text[begin:], flags=re.M)
    if match is None:
        raise ValueError(pattern)
    return 1 + source_text.count('\n', 0, begin + match.start())


def edition(root, rev):
    spec = source(root, rev, 'asllib/doc/asl.spec')
    # Restrict each search to the appropriate named function before testing its premise.
    literals = spec.index('typing function binop_literals(')
    dynamic = spec.index('semantics function eval_binop(')
    bits = spec.index('case bitvector {', literals)
    assert literals < bits < dynamic
    field_error = check(spec, r"case bitwise_different_bitwidths \{\s+list_len\(a\) != list_len\(b\);\s+--\s+TypeError\(TE_BO\);\s+\}", bits)
    field_result = check(spec, r"case concat_bits \{\s+op = BV_CONCAT;\s+--\s+L_Bitvector\(concat\(a, b\)\);\s+\}", bits)
    dynamic_result = check(spec, r"binop_literals\(op, l1, l2\) -> lit \| ;\s+--\s+NV_Literal\(lit\)", dynamic)
    dynamic_error = check(spec, r"binop_literals\(op, l1, l2\) -> TypeError\(_\) \| ;\s+--\s+DynamicError\(DE_BO\)", dynamic)
    typing = check(spec, r'case bits_concat \{\s+t1 =: T_Bits\(w1, _\);\s+t2 =: T_Bits\(w2, _\);\s+op = BV_CONCAT;', dynamic)
    expand = source(root, rev, 'asllib/aslspec/spec.ml')
    line = check(expand, r'(?:List\.concat_map|Utils\.list_concat_map) expand_case cases')
    return dict(revision=rev, unequal_width_error=field_error, concat=field_result,
                eval_binop_normal=dynamic_result, eval_binop_error=dynamic_error,
                accepted_operand_types=typing, case_expansion_spec_ml=line)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('herd', type=Path)
    cli.add_argument('aslref', type=lambda p: Path(p).resolve(strict=True))
    opts = cli.parse_args()
    reports = [edition(opts.herd, rev) for rev in [EAC1, DEV]]
    program = ("func join(x : bits(2), y : bit) => bits(3)\nbegin\n"
               "    return x :: y;\nend;\nfunc main() => integer\nbegin\n"
               "    println(UInt(join('10', '1')));\n    return 0;\nend;\n")
    with tempfile.TemporaryDirectory() as tmp:
        Path(tmp, 'probe.asl').write_text(program)
        run = subprocess.run([opts.aslref, '--type-check-strict', 'probe.asl'], cwd=tmp,
                             capture_output=True, text=True, check=False)
    if run.returncode != 0 or run.stderr or run.stdout.strip() != '5':
        raise ValueError((run.returncode, run.stderr, run.stdout))
    print(json.dumps(dict(editions=reports, syntax='ASL1', program=program,
                     expected_acl2_and_ocaml_normal=5, observed_aslref=5,
                     observation='A textual exceptional derivation is distinct from the observed executable result.'), indent=2))


if __name__ == '__main__':
    main()

"""Independently isolate front-end behaviors using synthetic ASL functions."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def invoke(argv, cwd, stdin=None):
    result = subprocess.run(argv, cwd=cwd, input=stdin, text=True, capture_output=True,
                            timeout=20, check=False)
    out = result.stdout
    if 'Type :? for help\n' in out:
        out = out.split('Type :? for help\n', 1)[1]
    return dict(exit=result.returncode, stdout=out.strip(), stderr=result.stderr.strip())


def probe(asli, prelude, aslref):
    branch = ('    if choose then\n        leaked = 17;\n'
              '    else\n        leaked = 29;\n    return leaked;\n')
    scope = 'integer ScopeProbe(boolean choose)\n'
    power = 'integer PowProbe(integer j)\n    return 2 ^ j;\n'
    fields = ("type FlagRec is (bit A, bit B)\ninteger FieldProbe()\n"
              "    FlagRec r;\n    r.A = '0';\n    r.B = '0';\n"
              "    r.[A,B] = '10';\n    return if r.A == '1' then 1 else 0;\n")
    boolean = ("integer BoolProbe(boolean a, boolean b)\n"
               "    return if a == b then 1 else 0;\n")
    specs = [
        ('multi-field', fields, ['FieldProbe()'], '0', '1'),
        ('boolean-equality', boolean, ['BoolProbe(TRUE,TRUE)', 'BoolProbe(TRUE,FALSE)'], None, '1\n0'),
        ('caret', power, ['PowProbe(0)'], '1', '2'),
        ('implicit', scope + branch, ['ScopeProbe(TRUE)', 'ScopeProbe(FALSE)'], '17\n29', None),
        ('explicit', scope + '    integer leaked;\n' + branch,
         ['ScopeProbe(TRUE)', 'ScopeProbe(FALSE)'], '17\n29', '17\n29'),
    ]
    with tempfile.TemporaryDirectory() as work:
        cwd = Path(work)
        shutil.copyfile(prelude, cwd / 'prelude.asl')
        rows = []
        for name, definition, queries, old_expected, new_expected in specs:
            (cwd / 'probe.asl').write_text(definition)
            main = 'func main() => integer\nbegin\n' + ''.join(
                f'    println({q});\n' for q in queries) + '    return 0;\nend;\n'
            (cwd / 'main.asl').write_text(main)
            old = invoke([asli, 'probe.asl'], cwd, '\n'.join(queries + [':q', '']))
            new = invoke([aslref, '--type-check-strict', '-0', 'probe.asl', 'main.asl'], cwd)
            if old_expected is None:
                diagnostics = old['stdout'] + old['stderr']
                if old['exit'] != 0 or diagnostics.count('Evaluation error: getFun eq_enum.0') != len(queries):
                    raise ValueError(f'{name}: expected the historical operator dispatch errors {old}')
            elif old['exit'] != 0 or old['stderr'] or old['stdout'] != old_expected:
                raise ValueError(f'{name}: unexpected ASLi result {old}')
            if new_expected is None:
                if new['exit'] != 1 or 'Undefined identifier' not in new['stderr'] or 'leaked' not in new['stderr']:
                    raise ValueError(f'{name}: missing ASLRef scope rejection {new}')
            elif new['exit'] != 0 or new['stdout'] != new_expected or new['stderr']:
                raise ValueError(f'{name}: unexpected ASLRef result {new}')
            rows.append(dict(case=name, legacy_function=definition, queries=queries,
                             aslref_main=main, historical_asli=old, aslref_strict_v0=new))
        return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ['asli', 'prelude', 'aslref']:
        parser.add_argument(arg, type=lambda p: Path(p).resolve(strict=True))
    args = parser.parse_args()
    report = dict(historical_revision='5565e7c78abb72a317940aafdd18b6be845b6640',
                  aslref_revision='6ec92b062e4fccd1e38317fe87ac90fc92fdab6b',
                  input_prelude_sha256=digest(args.prelude),
                  historical_command='asli probe.asl',
                  aslref_command='aslref --type-check-strict -0 probe.asl main.asl',
                  tests=probe(args.asli, args.prelude, args.aslref))
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Distinguish an actual ACL2 operation mutation from file-identity checks."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile
from prepare_arithmetic import HERD, lisp_chunks, segment, source


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--herd', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    external = source(args.herd, HERD, 'acl2/asl/operators.lisp',
                      '6b7a000e8f7bbbd5a44277616fd5b3e9023a4ebcf8a620692d3151d139392448')
    raw = segment(external, r'^\(define eval_binop\s', r'^\(')
    chunks = lisp_chunks(raw)
    rows = [i for i, (line, _) in enumerate(chunks) if '((:add :v_int :v_int)' in line]
    if len(rows) != 1:
        raise ValueError('expected one integer ADD clause')
    index = rows[0]
    old = chunks[index][0]
    new = old.replace('(+ v1.val v2.val)', '(- v1.val v2.val)')
    if old == new:
        raise ValueError('expected the ACL2 + primitive')
    [(changed_raw, changed_words)] = lisp_chunks(new)
    initial = '''import ASLLang.Arithmetic
open BinaryLCM.LanguageReference.Arithmetic
set_option maxRecDepth 64000
set_option maxHeartbeats 14000000
'''
    changed = initial + f'''def changedChunk : SExpr.Chunk :=
  ⟨{json.dumps(changed_raw)}, {json.dumps(changed_words)}, by decide +kernel⟩
def changedRules := loadRules (Input.binop.set {index} changedChunk) Input.primitive Input.condRule Input.binRule
def wanted := {{ expected with plus := {{ expected.plus with op := .sub }} }}
theorem changed_checked : changedRules = some wanted := by rfl
'''
    tests = {
        'arithmetic-positive': (initial + '''example : plus actualRules 15 3 = 18 := by rw [plus_exact]; decide
''', True),
        'arithmetic-changed-value': (changed + '''example : changedRules.map (fun r => plus r 15 3) = some 12 := by rw [changed_checked]; rfl
''', True),
        'arithmetic-false-old-result': (changed + '''example : changedRules.map (fun r => plus r 15 3) = some 18 := by rw [changed_checked]; decide
''', False),
        'arithmetic-unbound': (initial + f'''example : loadRules (Input.binop.eraseIdx {index}) Input.primitive Input.condRule Input.binRule = none := by rfl
''', True),
    }
    report = {}
    with tempfile.TemporaryDirectory() as d:
        root = Path(d)
        for name, (program, expected) in tests.items():
            src = root/'Check.lean'
            src.write_text(program)
            result = subprocess.run(['lean','-s','65536',str(src)], capture_output=True,
                                    text=True, cwd=root)
            log = result.stdout + result.stderr
            (out/(name+'.log')).write_text(log)
            if (result.returncode == 0) != expected:
                raise RuntimeError(f'{name} unexpected result: {log}')
            if not expected and 'proved that the proposition' not in log:
                raise RuntimeError(f'{name} rejected for an unintended reason: {log}')
            report[name] = {'exit_status':result.returncode, 'expected_acceptance':expected}
    (out/'arithmetic-controls.json').write_text(json.dumps(report,indent=2)+'\n')
    print('ACL2 integer ADD returned 18 on (15,3), changed SUB returned 12; old result rejected; deleting ADD prevents loading.')


if __name__ == '__main__':
    main()

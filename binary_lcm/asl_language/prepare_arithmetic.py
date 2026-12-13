#!/usr/bin/env python3
"""Load complete external definitions into the local Lean build, with byte provenance."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

HERD = '6ec92b062e4fccd1e38317fe87ac90fc92fdab6b'
ASLI = '5565e7c78abb72a317940aafdd18b6be845b6640'


def source(repo, revision, path, digest):
    data = subprocess.check_output(['git', '-C', repo, 'show', f'{revision}:{path}'])
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'unexpected bytes in {path}')
    return data.decode()


def segment(src, start, finish):
    starts = list(re.finditer(start, src, flags=re.M))
    if len(starts) != 1:
        raise ValueError(f'ambiguous source location: {start}')
    lo = starts[0].start()
    end = re.compile(finish, flags=re.M).search(src, starts[0].end())
    if end is None:
        raise ValueError(f'missing end of source segment {start}')
    return src[lo:end.start()]


def lisp_chunks(text):
    # The certificate proves every token, including double-quoted literals.
    # A newline ends a comment. Split only between physical lines outside strings.
    groups, parts, quoted, escape = [], [], False, False
    for line in text.splitlines(keepends=True):
        parts.append(line)
        for ch in line:
            if escape:
                escape = False
            elif quoted and ch == '\\':
                escape = True
            elif ch == '"':
                quoted = not quoted
            elif not quoted and ch == ';':
                break
        if not quoted:
            raw = ''.join(parts)
            words = [m.group() for m in re.finditer(
                r'"(?:\\.|[^"\\])*"|;[^\n]*|[()]|[^()\s;"]+', raw, re.S)
                if not m.group().startswith(';')]
            groups.append((raw, words))
            parts.clear()
    if parts:
        raise ValueError('unterminated Lisp string')
    return groups


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--herd', type=Path, required=True)
    p.add_argument('--legacy', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    args = p.parse_args()
    ops = source(args.herd, HERD, 'acl2/asl/operators.lisp', '6b7a000e8f7bbbd5a44277616fd5b3e9023a4ebcf8a620692d3151d139392448')
    model = source(args.herd, HERD, 'acl2/asl/interp.lisp', '263dc835971d84c54518f2cb03cbfa4bca661d0417e88712dee5a53241960105')
    spec = source(args.herd, HERD, 'asllib/doc/asl.spec', '7d1d74b5b5ab96e001db977fbf9f83aa8330738a7a66309fac30ee9b41fd3624')
    old = source(args.legacy, ASLI, 'primops.ml', 'ce17f7b8ebb3c910918ef1f8bb921ca0a589ef6473c024de2e074d96b6b277ae')
    prelude = source(args.legacy, ASLI, 'prelude.asl', '27c90bd35439ae5afa7c99001bf9354a92fc654aa42b665a8ba943dd52a20414')
    grammar = source(args.legacy, ASLI, 'asl.ott', '935369dd7448bcfbe003eb6310d5818827bb76b09b7a55d46c08231203849c28')
    values = source(args.legacy, ASLI, 'value.ml', 'e7e9a08bf30f48df4b4b5acd9cfde3ba44e9a61bd6553a72b7251d3ad5753713')
    evaluator = source(args.legacy, ASLI, 'eval.ml', '52c0f18436a82f5bac67eafcd1fa578051a58110fc358fac65022bc6057fc9bd')
    eval_expr = segment(spec, r'^semantics relation eval_expr\(', r'^render rule')
    sources = {
        'binop': segment(ops, r'^\(define eval_binop\s', r'^\('),
        'primitive': segment(model, r'^\(define eval_primitive\s', r'^\('),
        'sliceSub': segment(model, r'^\(define slices_sub\s', r'^\('),
        'condRule': segment(eval_expr, r'^  case ECond \{\n    e =: E_Cond\(e_cond', r'^  case '),
        'binRule': segment(eval_expr, r'^  case Binop \{\n    e =: E_Binop', r'^  case '),
    }
    sources['powerBinding'] = next(l for l in prelude.splitlines() if l.startswith('__operator2 ^ ='))
    sources['powerGrammar'] = next(l for l in grammar.splitlines() if re.fullmatch(r'\s*\| \^\s+:: :: Power', l))
    sources['powerCode'] = segment(prelude, r'^integer pow_int_int\(', r'^real pow_real_int')
    sources['powerTwo'] = next(l for l in old.splitlines() if l.startswith('let prim_pow2_int '))
    for name in ['prim_add_int', 'prim_sub_int', 'prim_eq_int', 'prim_cvt_bits_uint', 'prim_cvt_bits_sint']:
        sources[name] = segment(old, '^let '+name+r'\s', r'^let ')
    args.out.parent.mkdir(parents=True, exist_ok=True)
    with args.out.open('w') as f:
        f.write('import ASLLang.ArithmeticReader\nnamespace BinaryLCM.LanguageReference.Arithmetic.Input\n')
        f.write('set_option maxRecDepth 64000\nset_option maxHeartbeats 3000000\n')
        for name, src in sources.items():
            if name in ('condRule','binRule'):
                f.write(f'def {name} : List String := {json.dumps(src.rstrip().splitlines())}\n')
                continue
            if name in ('binop','primitive','sliceSub'):
                parts = lisp_chunks(src)
                for i, (raw, tokens) in enumerate(parts):
                    f.write(f'private def {name}{i} : SExpr.Chunk := ⟨{json.dumps(raw)}, {json.dumps(tokens)}, by decide +kernel⟩\n')
                names = ', '.join(f'{name}{i}' for i in range(len(parts)))
                f.write(f'def {name} : List SExpr.Chunk := [{names}]\n')
                continue
            f.write(f'def {name} : String := {json.dumps(src.rstrip(),ensure_ascii=False)}\n')
        f.write('end BinaryLCM.LanguageReference.Arithmetic.Input\n')
    dispatch = {
        'evalCall': segment(evaluator, r'^and eval_call ', r'^\(\*\* Evaluate call to function \*\)'),
        'evalPrefix': segment(values, r'^let eval_prim ', r'^    \| \("cvt_int_real",'),
        'directPower': segment(old, r'^let prim_pow_int_int ', r'^\(\*'),
    }
    with args.out.with_name('ArithmeticDispatchInputs.lean').open('w') as f:
        f.write('namespace BinaryLCM.LanguageReference.Arithmetic.Input\n')
        for name, src in dispatch.items():
            f.write(f'def {name} : List String := {json.dumps(src.rstrip().splitlines())}\n')
        f.write('end BinaryLCM.LanguageReference.Arithmetic.Input\n')


if __name__ == '__main__':
    main()

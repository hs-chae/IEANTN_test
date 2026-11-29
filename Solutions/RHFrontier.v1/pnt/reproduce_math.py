#!/usr/bin/env python3
"""Freshly compile the pinned PNT proof closure against validated generic libraries.

A generic context is produced/validated by the campaign's public bootstrap; no
application proof object is reused. This script does not claim to rebuild Lean
or Mathlib, verify external literature, or complete a C-source proof by itself.
"""
import argparse
import hashlib
import json
import os
import re
import subprocess
import time
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def strict_json(path):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, 'Duplicate JSON key: ' + key)
            result[key] = value
        return result

    def invalid_constant(value):
        raise ValueError('Nonfinite JSON constant: ' + value)

    result = json.loads(path.read_bytes(), object_pairs_hook=pairs,
                        parse_constant=invalid_constant)
    require(isinstance(result, dict), 'A JSON object is required')
    return result


def owned_bytes(root):
    return sum(p.stat().st_size for p in root.rglob('*') if p.is_file())


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository', required=True, type=Path)
    parser.add_argument('--context', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    repo = args.repository.resolve(strict=True)
    context = strict_json(args.context)
    pins_file = Path(__file__).with_name('MATH_SOURCES.json')
    pins = strict_json(pins_file)
    require(pins['format'] == 'RH_FRONTIER_PNT_MATH_SOURCE_PINS_V1', 'Unsupported pins')
    require(not args.out.exists(), 'Fresh output directory required')
    compiler = Path(context['compiler']).resolve(strict=True)
    require(sha(compiler) == context['compiler_sha256'] == pins['compiler_sha256'],
            'Compiler identity mismatch')
    for entry in pins['modules']:
        relative = Path(entry['source_relative'])
        require(not relative.is_absolute() and '..' not in relative.parts, 'Unsafe source path')
        require(sha(repo / relative) == entry['source_sha256'], 'Source hash mismatch: ' + str(relative))
    require(len(set(pins['theorems'])) == len(pins['theorems']), 'Duplicate theorem root')
    args.out.mkdir(parents=True)
    objects = args.out / 'objects'
    objects.mkdir()
    env = os.environ.copy()
    env['LEAN_PATH'] = str(objects.resolve()) + ':' + context['generic_lean_path']
    rows = []
    started = time.monotonic()
    audit = args.out / 'PNTProofAudit.lean'
    audit.write_text('\n'.join('import ' + m for m in pins['roots']) + '\n' +
                     '\n'.join('#print axioms ' + n for n in pins['theorems']) + '\n')
    tasks = [(e['module'], repo / e['source_relative']) for e in pins['modules']]
    tasks.append(('PNTProofAudit', audit.resolve()))
    for module, source in tasks:
        obj = objects.joinpath(*module.split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        name = module.replace('.', '_')
        log = args.out / (name + '.log')
        metrics = args.out / (name + '.time')
        command = ['/usr/bin/time', '-v', '-o', str(metrics.resolve()), str(compiler),
                   '-o', str(obj.resolve()), str(source)]
        t = time.monotonic()
        run = subprocess.run(command, cwd=source.parent if module == "PNTProofAudit" else repo,
                             env=env, text=True, capture_output=True)
        output = run.stdout + run.stderr
        log.write_text(output)
        memory = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)', metrics.read_text())
        rows.append({'module': module, 'source': str(source), 'source_sha256': sha(source),
                     'object_sha256': sha(obj) if run.returncode == 0 else None,
                     'returncode': run.returncode, 'elapsed_seconds': time.monotonic() - t,
                     'peak_child_rss_KiB': int(memory.group(1)) if memory else None,
                     'log': str(log), 'log_sha256': sha(log),
                     'time_receipt': str(metrics), 'command': command})
        print(module, run.returncode, round(rows[-1]['elapsed_seconds'], 3), flush=True)
        if run.returncode:
            (args.out / 'FAILED_PROGRESS.json').write_text(json.dumps({'rows': rows}, indent=2) + '\n')
            raise RuntimeError('Compilation failed; inspect ' + str(log))
    text = (args.out / 'PNTProofAudit.log').read_text()
    found = {}
    for match in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", text):
        name = match.group(1)
        require(name not in found, 'Duplicate axiom receipt: ' + name)
        axioms = set() if match.group(2) is None else {x.strip() for x in match.group(2).split(',') if x.strip()}
        require(axioms <= {'propext', 'Classical.choice', 'Quot.sound'}, 'Unapproved axiom at ' + name)
        found[name] = sorted(axioms)
    require(set(found) == set(pins['theorems']), 'Incomplete or unexpected theorem axiom receipts')
    result = {'status': 'PASS_FRESH_' + str(len(pins['modules'])) + '_MODULE_PNT_AND_EXACT_AXIOM_AUDIT',
              'script_sha256': sha(Path(__file__)), 'pins_sha256': sha(pins_file),
              'generic_context': str(args.context.resolve()), 'generic_context_sha256': sha(args.context),
              'compiler': str(compiler), 'compiler_sha256': sha(compiler),
              'generic_dependencies': context['generic_dependencies'],
              'application_objects_reused': False, 'rows': rows, 'theorem_axioms': found,
              'elapsed_seconds': time.monotonic() - started,
              'peak_child_rss_KiB': max(r['peak_child_rss_KiB'] or 0 for r in rows),
              'disk_owned_bytes_before_final_receipt': owned_bytes(args.out),
              'oom_observation': 'No owned subprocess failed; no host-wide OOM assertion',
              'remaining_boundary': 'External mathematical providers remain explicit theorem parameters; '
                                    'generic compiler/libraries/runtime/hardware are trusted. This is '
                                    'kernel mathematics, not source-first C program verification.'}
    temporary = args.out / 'RESULT.pending.json'
    temporary.write_text(json.dumps(result, indent=2) + '\n')
    temporary.rename(args.out / 'RESULT.json')
    print(result['status'], len(found), 'theorem roots', flush=True)


if __name__ == '__main__':
    main()

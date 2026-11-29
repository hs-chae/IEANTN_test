#!/usr/bin/env python3
# Copyright (c) 2026 IEANTN contributors.
# Released under the Apache 2.0 license; see LICENSE.
# Authors: IEANTN RH frontier research team
"""Recompile the exact checkpoint components; this is not source-first PV."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import time


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read_json(path):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'Duplicate JSON key: ' + key)
            result[key] = value
        return result

    def finite_float(token):
        value = float(token)
        need(math.isfinite(value), 'Nonfinite JSON number')
        return value

    def invalid_constant(token):
        raise ValueError('Invalid JSON constant: ' + token)

    return json.loads(path.read_text(), object_pairs_hook=pairs,
                      parse_float=finite_float, parse_constant=invalid_constant)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    project = Path(__file__).resolve().parents[1]
    repository = project.parents[1]
    need(not os.path.lexists(args.out), 'Fresh output directory required')
    manifest = read_json(project / 'evidence/checkpoint1/BUILD.json')
    rows = manifest['rows']
    need(manifest['application_objects_reused'] is False and len(rows) == 13,
         'Exact thirteen-module checkpoint required')
    for row in rows:
        source = repository / row['source']
        need(source.resolve().is_relative_to(repository) and source.is_file()
             and not source.is_symlink() and sha(source) == row['source_sha256'],
             'Pinned application source differs: ' + row['source'])
    args.out.mkdir(parents=True)
    context_path = args.out / 'validated-context.json'
    bootstrap = repository / 'Solutions/RH080Next.v1/reproduction/bootstrap_context.py'
    subprocess.run([sys.executable, str(bootstrap), '--from-context', str(args.context),
                    '--output', str(context_path)], check=True)
    context = read_json(context_path)
    objects = args.out / 'objects'
    objects.mkdir()
    environment = dict(os.environ, LEAN_PATH=str(objects.resolve()) + ':' +
                       context['generic_lean_path'])
    results = []
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for number, row in enumerate(rows, 1):
        source = repository / row['source']
        target = objects / (row['module'].replace('.', '/') + '.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        stem = args.out / (str(number).zfill(2) + '-' + row['module'].replace('.', '_'))
        command = [context['compiler'], str(source), '-o', str(target.resolve())]
        cwd = repository if row['module'].startswith('IEANTN.') else source.parent
        started = time.monotonic()
        result = subprocess.run(command, cwd=cwd, env=environment, text=True,
                                capture_output=True)
        stem.with_suffix('.stdout').write_text(result.stdout)
        stem.with_suffix('.stderr').write_text(result.stderr)
        need(result.returncode == 0 and sha(source) == row['source_sha256'],
             'Compiler failure or source changed: ' + row['module'])
        axioms = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", result.stdout, re.S)
        need(row['module'] not in manifest['roots'] or len(axioms) > 0,
             'Missing root axiom audit: ' + row['module'])
        for group in axioms:
            need(set(x.strip() for x in group.split(',') if x.strip()) <= allowed,
                 'Unexpected theorem axiom')
        need('sorryAx' not in result.stdout, 'Unproved declaration in compiler output')
        results.append({'module': row['module'], 'source_sha256': sha(source),
                        'object_sha256': sha(target), 'returncode': result.returncode,
                        'seconds': time.monotonic() - started, 'argv': command,
                        'printed_axiom_audits': len(axioms)})
    receipt = {'status': 'PASS_EXACT_CHECKPOINT_COMPONENT_SOURCE_COLD_REPLAY',
               'scope': 'Components only; not completed new ANT numerical claims or campaign',
               'application_objects_reused': False, 'modules': results,
               'compiler_sha256': context['compiler_sha256'],
               'driver_sha256': sha(Path(__file__)), 'context_sha256': sha(context_path)}
    final = args.out / 'RESULT.json'
    temporary = args.out / '.RESULT.pending'
    temporary.write_text(json.dumps(receipt, indent=2) + '\n')
    os.link(temporary, final)
    temporary.unlink()
    print(json.dumps({'status': receipt['status'], 'modules': len(results)}))


if __name__ == '__main__':
    main()

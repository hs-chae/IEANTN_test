#!/usr/bin/env python3
"""Rebuild any selected closure from bundled sources plus pinned generic libs.

No accepted application object or original absolute workspace path is needed.
The source archive has module/path.lean entries (the D readable-source tree).
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from common import need, pin, read, save, sha

GENERIC = {'Mathlib', 'Lean', 'Init', 'Std', 'Aesop', 'Batteries', 'Qq',
           'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient'}


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--index', type=Path, required=True)
    p.add_argument('--source-tree', type=Path, required=True)
    p.add_argument('--context', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--root', action='append', required=True)
    a = p.parse_args()
    need(not a.out.exists(), 'Fresh source-cold replay required')
    index, context = read(a.index), read(a.context)
    need(sha(context['compiler']) == context['compiler_sha256'], 'Compiler differs')
    rows = {r['module']: r for r in index['rows']}
    need(len(rows) == len(index['rows']), 'Duplicate module identity')
    ordered, seen = [], set()

    def visit(n):
        if n in seen or n.split('.')[0] in GENERIC:
            return
        need(n in rows, 'Unindexed dependency: ' + n)
        source = a.source_tree / (n.replace('.', '/') + '.lean')
        need(sha(source) == rows[n]['source_sha256'], 'Bundled written source differs: ' + n)
        seen.add(n)
        for dep in rows[n]['imports']:
            visit(dep)
        ordered.append(n)

    for root in a.root:
        visit(root)
    a.out.mkdir()
    sources, objects, logs = [a.out / name for name in ['sources', 'objects', 'logs']]
    for path in [sources, objects, logs]:
        path.mkdir()
    save(a.out / 'PLAN.json', {'index': pin(a.index), 'context': pin(a.context),
        'driver': pin(Path(__file__).resolve()), 'roots': a.root, 'modules': ordered,
        'accepted_application_objects_required': False, 'application_objects_reused': False})
    env = dict(os.environ, LEAN_PATH=str(objects) + ':' + context['generic_lean_path'],
               PYTHONDONTWRITEBYTECODE='1')
    results = []
    for n in ordered:
        relative = n.replace('.', '/')
        source, obj = sources / (relative + '.lean'), objects / (relative + '.olean')
        source.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(a.source_tree / (relative + '.lean'), source)
        command = [context['compiler'], '-j2', '--root=' + str(sources),
                   '-o', str(obj), str(source)]
        stem = n.replace('.', '_')
        out, err, timing = [logs / (stem + ext) for ext in ['.stdout', '.stderr', '.time']]
        started = time.monotonic()
        with out.open('xb') as stdout, err.open('xb') as stderr:
            proc = subprocess.run(['/usr/bin/time', '-v', '-o', str(timing), *command],
                                  cwd=sources, env=env, stdout=stdout, stderr=stderr)
        row = {'module': n, 'source': pin(source), 'command': command,
               'returncode': proc.returncode, 'seconds': time.monotonic() - started,
               'stdout': pin(out), 'stderr': pin(err), 'time': pin(timing)}
        diagnostic = out.read_text() + '\n' + err.read_text()
        need(proc.returncode == 0 and re.search(r'PANIC|error(?:\([^)]*\))?:', diagnostic,
                                              re.I) is None, 'Cold replay failed: ' + n)
        row['object'] = pin(obj)
        results.append(row)
        save(logs / (stem + '.RESULT.json'), row)
        print(n, 'ACCEPTED', flush=True)
    save(a.out / 'RESULT.json', {'status': 'PASS_FRESH_SOURCE_ONLY_SELECTED_CLOSURE',
         'plan': pin(a.out / 'PLAN.json'), 'rows': results, 'roots': a.root,
         'application_objects_reused': False, 'generic_libraries_reused': True,
         'scope': 'Compiler acceptance of exact written sources; root axiom logs preserved. '
                  'Independent mathematical/source audit remains separate.', 'model_calls': 0})


if __name__ == '__main__':
    main()

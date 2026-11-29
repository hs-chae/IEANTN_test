#!/usr/bin/env python3
"""Fresh source builds of the exact accepted moment K/D exposure components.

This prepares evidence and objects only. It never launches model inference.
"""
from __future__ import annotations
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
from common import need, pin, read, save, sha

GENERIC = {'Mathlib', 'Init', 'Lean', 'Std', 'Aesop', 'Batteries', 'Qq',
           'ProofWidgets', 'Plausible', 'LeanSearchClient', 'ImportGraph'}
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--index', type=Path, required=True)
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    need(not args.out.exists(), 'Fresh moment support directory required')
    args.out.mkdir(parents=True)
    index = read(args.index)
    context = read(args.context)
    need(sha(context['compiler']) == context['compiler_sha256'], 'Compiler changed')
    source_root = Path(index['source_root'])
    rows = {row['module']: row for row in index['rows']}
    need(len(rows) == len(index['rows']), 'Collapsed written module identity')
    for row in rows.values():
        need(sha(source_root / row['source']) == row['source_sha256'], 'Source changed')
        need(sha(row['accepted_associated_object']) == row['object_sha256'],
             'Accepted associated object changed')
    plan = {'status': 'SOURCE_COLD_COMPONENT_REPLAY_PLAN_NO_INFERENCE',
            'index': pin(args.index), 'context': pin(args.context),
            'driver': pin(Path(__file__).resolve()),
            'K_modules': index['K_import_modules'], 'D_modules': index['D_import_modules'],
            'application_objects_reused': False, 'model_calls': 0}
    save(args.out / 'PLAN.json', plan)

    def build(arm):
        modules = set(index[arm + '_import_modules'])
        ordered, seen = [], set()

        def visit(name):
            if name.split('.')[0] in GENERIC or name in seen:
                return
            need(name in modules and name in rows, 'Unindexed application dependency ' + name)
            seen.add(name)
            for dependency in rows[name]['imports']:
                visit(dependency)
            ordered.append(name)

        visit(index[arm + '_root'])
        need(seen == modules, 'Index root closure differs from declared population')
        directory = args.out / arm
        source, objects, logs = directory / 'source', directory / 'objects', directory / 'logs'
        for path in [source, objects, logs]:
            path.mkdir(parents=True)
        env = dict(os.environ, LEAN_PATH=str(objects) + ':' + context['generic_lean_path'])
        commands = []
        facade = 'FrontierMomentPack' if arm == 'K' else 'FrontierMomentPVPack'
        for name in ordered + [facade]:
            relative = name.replace('.', '/') + '.lean'
            origin = (source_root / rows[name]['source'] if name in rows
                      else Path(__file__).resolve().parent / (name + '.lean'))
            copied = source / relative
            copied.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(origin, copied)
            destination = objects / (name.replace('.', '/') + '.olean')
            destination.parent.mkdir(parents=True, exist_ok=True)
            stem = name.replace('.', '_')
            stdout, stderr, timing = [logs / (stem + suffix)
                                       for suffix in ['.stdout', '.stderr', '.time']]
            command = [context['compiler'], '-j2', '--root=' + str(source),
                       '-o', str(destination), str(copied)]
            started = time.monotonic()
            with stdout.open('x') as out, stderr.open('x') as err:
                result = subprocess.run(['/usr/bin/time', '-v', '-o', str(timing), *command],
                                        cwd=source, env=env, stdout=out, stderr=err)
            row = {'module': name, 'source': str(copied), 'origin': str(origin),
                   'source_sha256': sha(copied), 'command': command,
                   'returncode': result.returncode, 'seconds': time.monotonic() - started,
                   'stdout_sha256': sha(stdout), 'stderr_sha256': sha(stderr),
                   'time_sha256': sha(timing)}
            if result.returncode == 0:
                row.update(object=str(destination), object_sha256=sha(destination))
            commands.append(row)
            save(logs / (stem + '.RESULT.json'), row)
            diagnostic = stdout.read_text() + '\n' + stderr.read_text()
            need(result.returncode == 0 and
                 re.search(r'PANIC|error(?:\([^)]*\))?:', diagnostic, re.I) is None,
                 'Moment source-cold build failed: ' + name)
        theorem = ('RHFrontier.Exposure.moment_caps' if arm == 'K'
                   else 'RHFrontier.Exposure.source_moment_caps')
        text = (logs / (facade + '.stdout')).read_text()
        matches = re.findall("'" + re.escape(theorem) + r"' depends on axioms: \[([^]]*)\]",
                             text, re.S)
        need(len(matches) == 1, 'Facade root axiom evidence missing')
        axes = {entry.strip() for entry in matches[0].split(',') if entry.strip()}
        need(axes <= ALLOWED_AXIOMS, 'Nonstandard facade axiom')
        receipt = {'status': 'PASS_SOURCE_COLD_MOMENT_' + arm + '_COMPONENT_FACADE',
                   'commands': commands, 'theorem': theorem, 'standard_axioms': sorted(axes),
                   'application_objects_reused': False, 'model_calls': 0,
                   'compiler_sha256': context['compiler_sha256']}
        save(directory / 'RESULT.json', receipt)
        return receipt

    with ThreadPoolExecutor(max_workers=2) as pool:
        receipts = list(pool.map(build, ['K', 'D']))
    save(args.out / 'RESULT.json', {'status': 'PASS_FRESH_MATCHED_MOMENT_COMPONENTS_NO_INFERENCE',
                                  'components': receipts, 'plan_sha256': sha(args.out / 'PLAN.json'),
                                  'model_calls': 0})
    print('PASS_MOMENT_COMPONENTS_K_D_NO_INFERENCE')


if __name__ == '__main__':
    main()

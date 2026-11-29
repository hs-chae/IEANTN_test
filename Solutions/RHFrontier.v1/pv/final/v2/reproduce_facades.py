#!/usr/bin/env python3
"""Compile exactly five import-only Solution facades after the full source replay."""
import argparse
import importlib.util
import os
from pathlib import Path
import re
import subprocess
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('replay', HERE/'reproduce.py')
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)
need, sha, load, publish = replay.need, replay.sha, replay.load, replay.publish


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository', type=Path, required=True)
    ap.add_argument('--context', type=Path, required=True)
    ap.add_argument('--full-run', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--preflight-only', action='store_true')
    a = ap.parse_args()
    need(not a.out.exists(), 'fresh output required')
    repo = a.repository.resolve(strict=True)
    need(sha(HERE/'SOURCES.json') == replay.PIN, 'full source manifest differs')
    manifest = load(HERE/'SOURCES.json')
    declarations = {r['module']: r for r in manifest['modules']}
    facades = load(HERE/'FACADES.json')['files']
    need(len(facades) == 5 and len({r['path'] for r in facades}) == 5,
         'exact five distinct written facades required')
    for row in facades:
        source = replay.relative(repo, row['path'])
        need(sha(source) == row['sha256'], 'actual Solution facade differs')
        text = re.sub(r'/\-.*?\-/', '', source.read_text(), flags=re.S)
        imports = []
        for line in text.splitlines():
            line = line.split('--', 1)[0].strip()
            if not line:
                continue
            need(line.startswith('import '), 'facade is no longer import-only')
            imports += line[7:].split()
        need(imports == row['imports'] and all(n in declarations for n in imports),
             'facade imports differ from complete source graph')
    a.out.mkdir(parents=True)
    if a.preflight_only:
        publish(a.out/'RESULT.json', dict(status='FIVE_FACADE_SOURCE_PREFLIGHT_NO_PROOF_ACCEPTANCE',
            files=facades, full_source_manifest_sha256=replay.PIN))
        print('FIVE_FACADE_SOURCE_PREFLIGHT_NO_PROOF_ACCEPTANCE')
        return
    ctx = load(a.context)
    need(sha(Path(ctx['compiler'])) == manifest['compiler_sha256'], 'compiler differs')
    result = load(a.full_run/'RESULT.json')
    status = result['status']
    expected = {}
    if status in ['PASS_ALL_FROZEN_REGISTERED_CURRENT_MATH_SOURCE_REPLAY',
                  'PASS_ALL_REGISTERED_MODULAR_SAME_GRAPH_SOURCE_REPLAY']:
        need(result['modules'] == 2443 and result['full_scope'] is True and
             result['manifest_sha256'] == replay.PIN and
             sha(a.full_run/'SOURCES.json') == replay.PIN, 'full public replay differs')
        oldctx = load(a.full_run/'validated-context.json')
        prefix = load(a.full_run/'PREFIX_ACCEPTANCE.json')['modules']
        expected.update({n: r['compiled']['object_sha256'] for n, r in prefix.items()})
        expected.update({r['module']: r['object_sha256'] for r in result['rows']})
    else:
        need(status == 'PASS_COMBINED_CURRENT_STUDY_SOURCE_CLOSURE_ALL_REGISTERED_MODULES'
             and result['source_modules'] == 2443 and
             result['source_inventory_sha256'] == manifest['staged_source_inventory_sha256']
             and result['old_predecessor_application_cache_used'] is False
             and result['full1824_terminal_receipt_sha256']
             and result['original2393_terminal_receipt_sha256'],
             'complete combined current-study2443 terminal absent')
        oldctx = load(a.full_run/'GENERIC_CONTEXT.json')
        plan = load(a.full_run/'REUSE_PLAN.json')
        expected.update({r['module']: r['object_sha256'] for r in plan['reusable_modules']})
        expected.update({r['module']: r['object_sha256'] for r in result['new_source_compiler_rows']})
        expected.update({r['module']: r['object_sha256'] for r in result['new_full_prefix_admissions']})
    need(len(expected) == 2443 and set(expected) == set(declarations), 'incomplete proof namespace')
    need(oldctx['compiler_sha256'] == ctx['compiler_sha256'] and
         oldctx['generic_dependencies'] == ctx['generic_dependencies'] and
         oldctx['generic_lean_path'] == ctx['generic_lean_path'], 'actual generic context differs')
    required = set()

    def visit(name):
        if name in required:
            return
        required.add(name)
        for dep in declarations[name]['imports']:
            if dep in declarations:
                visit(dep)

    for row in facades:
        for name in row['imports']:
            visit(name)
    for name in required:
        obj = a.full_run/'objects'/Path(*name.split('.')).with_suffix('.olean')
        need(sha(obj) == expected[name], 'required full source proof object differs '+name)
    receipts = []
    for row in facades:
        source = replay.relative(repo, row['path'])
        label = source.parent.name
        out = a.out/label
        out.mkdir()
        objects = out/'objects'
        objects.mkdir()
        target = objects/'Solution.olean'
        env = dict(os.environ, LEAN_PATH=str(objects.resolve())+':'+
                   str((a.full_run/'objects').resolve())+':'+ctx['generic_lean_path'])
        command = [ctx['compiler'], '-j1', '-DElab.async=false', '--root='+str(source.parent),
                   '-o', str(target.resolve()), str(source)]
        started = time.monotonic()
        with (out/'stdout').open('wb') as stdout, (out/'stderr').open('wb') as stderr:
            p = subprocess.run(['/usr/bin/time', '-v', '-o', str(out/'time'), *command],
                               cwd=source.parent, env=env, stdout=stdout, stderr=stderr)
        need(p.returncode == 0 and target.exists() and sha(source) == row['sha256'],
             'actual facade compilation failed '+row['path'])
        receipts.append(dict(source=row['path'], source_sha256=row['sha256'],
            returncode=p.returncode, command=command, object_sha256=sha(target),
            seconds=time.monotonic()-started, stdout_sha256=sha(out/'stdout'),
            stderr_sha256=sha(out/'stderr'), time_sha256=sha(out/'time')))
    publish(a.out/'RESULT.json', dict(status='PASS_EXACT_FIVE_SOLUTION_FACADES_AFTER_FULL2443',
        files=receipts, full_terminal_receipt_sha256=sha(a.full_run/'RESULT.json'),
        full_source_manifest_sha256=replay.PIN, verified_required_import_objects=len(required),
        generic_context_sha256=sha(a.context), compiler_sha256=ctx['compiler_sha256'],
        previous_study_or_development_application_objects_used=False,
        same_name_Solution_modules_isolated_per_package=True))
    print('PASS_EXACT_FIVE_SOLUTION_FACADES_AFTER_FULL2443')


if __name__ == '__main__':
    main()

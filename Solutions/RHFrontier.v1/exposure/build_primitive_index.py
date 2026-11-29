#!/usr/bin/env python3
"""Select exact mathematical import closures before streaming their file hashes."""
from __future__ import annotations
import argparse
from pathlib import Path
import re
from common import need, read, save, sha

GENERIC = {'Mathlib', 'Lean', 'Init', 'Std', 'Aesop', 'Batteries', 'Qq',
           'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient'}


def imports(path):
    result = []
    for line in Path(path).read_text().splitlines():
        match = re.match(r'^\s*(?:public\s+|private\s+)?import\s+(.+)', line)
        if match:
            for name in match[1].split('--', 1)[0].split():
                need(re.fullmatch(r'[A-Za-z_][A-Za-z_0-9.]*', name), 'Unexpected import syntax')
                result.append(name)
    return result


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--plan', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    plan = read(args.plan)
    repository = Path(plan['repository'])
    data = Path(plan['data'])
    old = Path(plan['old_bank'])
    index = {}

    def add(name, source, obj, expected, bank):
        # Unselected historical entries are metadata only; no large object read occurs here.
        index[name] = {'module': name, 'source': str(source), 'object': str(obj),
                       'source_sha256': expected, 'association_bank': str(bank)}

    old_plan = read(old / 'PLAN.json')
    for row in old_plan['accepted_dependencies']:
        origin = Path(row['source_origin'])
        prefix = '/data/ivy-rh080-next-20261125/network/'
        if str(origin).startswith(prefix):
            origin = repository / str(origin)[len(prefix):]
        if not origin.is_file():
            origin = Path(row['snapshot'])
        obj = old / 'objects' / (row['module'].replace('.', '/') + '.olean')
        add(row['module'], origin, obj, row['source_sha256'], old / 'PLAN.json')
    for component in plan['indexed_components']:
        path = Path(component)
        for row in read(path)['rows']:
            add(row['module'], row['source'], row['object'], row['source_sha256'], path)
    for row in plan['own_modules']:
        receipt = read(row['receipt'])
        add(row['module'], row['source'], row['object'], receipt['source_sha256'], row['receipt'])
    forest = data / 'pv/population-forest-verification-v1/compile'
    forest_plan = read(forest / 'PLAN.json')
    for row in forest_plan['sources']:
        relative = Path(row['file'])
        if relative.suffix == '.lean':
            add(relative.stem, forest / 'sources' / relative,
                forest / 'objects' / (relative.stem + '.olean'), row['sha256'],
                forest / 'RESULT.json')
    moment = data / 'exposure-moment-source-cold-v1'
    for arm in ['D', 'K']:
        for row in read(moment / arm / 'RESULT.json')['commands']:
            add(row['module'], row['source'], row['object'], row['source_sha256'],
                moment / arm / 'RESULT.json')

    ordered, seen, missing = [], set(), set()

    def visit(name):
        if name.split('.')[0] in GENERIC or name in seen:
            return
        if name not in index:
            missing.add(name)
            return
        row = index[name]
        source, obj = Path(row['source']), Path(row['object'])
        need(source.is_file() and obj.is_file(), 'Missing selected source/object: ' + name)
        need(sha(source) == row['source_sha256'], 'Changed selected written source: ' + name)
        seen.add(name)
        row['imports'] = imports(source)
        for dependency in row['imports']:
            visit(dependency)
        row['object_sha256'] = sha(obj)
        ordered.append(row)

    for root in plan['kernel_roots'] + plan['D_extra_roots']:
        visit(root)
    result = {'schema': 'RH_FRONTIER_SELECTED_COMPONENT_INDEX_V1',
              'status': 'SELECTED_IMPORT_CLOSURE_PINNED_NO_INFERENCE' if not missing
              else 'PENDING_MISSING_SELECTED_MODULES_NO_INFERENCE',
              'selection_creator': 'root-approved task ancestor scope; frontier_gaps closure builder',
              'kernel_roots': plan['kernel_roots'], 'D_extra_roots': plan['D_extra_roots'],
              'missing': sorted(missing), 'rows': ordered, 'plan_sha256': sha(args.plan),
              'not_an_all_IEANTN_source_claim_audit': True, 'model_calls': 0}
    save(args.out, result)
    print('SELECTED_MODULES', len(ordered), 'MISSING', sorted(missing))


if __name__ == '__main__':
    main()

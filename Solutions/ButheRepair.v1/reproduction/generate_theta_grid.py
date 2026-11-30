#!/usr/bin/env python3
"""Generate modular all-real consumers of the frozen 13,398-block prime bank.

Generation is not acceptance: each emitted Lean theorem must be compiled. The
untrusted grid producer and this script contribute no mathematical assumptions.
"""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import re
import sys


GRID_SHA256 = '0ab5f60c28d1f26e1fe176157afc550dff317f32d30520e96f35d1f1f7b66618'
COLUMNS = ['a', 'b', 'lower_a', 'upper_a', 'count', 'moment', 'lower_b', 'upper_b']
INITIAL = (12000, 11840485572386, 11840486860834)
FINAL = (10000000, 9995179151743396, 9995180211789339)
GROUP = 128
HEADER = '''/-
Copyright (c) 2026 IEANTN contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI (Codex)
-/
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(2**20), b''):
            digest.update(block)
    return digest.hexdigest()


def joined(names):
    require(bool(names), 'Cannot compose an empty segment list')
    if len(names) == 1:
        return names[0]
    middle = len(names)//2
    return '(' + joined(names[:middle]) + ').trans (' + joined(names[middle:]) + ')'


def segment_type(first, last):
    return 'Segment {} {} {} {} {} {}'.format(
        first['a'], last['b'], first['lower_a'], first['upper_a'],
        last['lower_b'], last['upper_b'])


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__)
    parser.add_argument('--grid', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    require(args.grid.is_file(), 'Grid file does not exist')
    require(sha(args.grid) == GRID_SHA256, 'Frozen numerical grid identity differs')
    require(not args.out.exists(), 'A fresh output directory is required')
    with args.grid.open(newline='', encoding='ascii') as handle:
        reader = csv.DictReader(handle)
        require(reader.fieldnames == COLUMNS, 'Exact ordered CSV schema required')
        rows = []
        endpoint = INITIAL
        for index, raw in enumerate(reader):
            require(set(raw) == set(COLUMNS) and None not in raw,
                    'Malformed row at index ' + str(index))
            require(all(isinstance(value, str) and re.fullmatch(r'0|[1-9][0-9]*', value)
                        for value in raw.values()), 'Canonical unsigned integers required')
            row = {name: int(raw[name]) for name in COLUMNS}
            require((row['a'], row['lower_a'], row['upper_a']) == endpoint,
                    'Noncontiguous grid or prefix words')
            require(12000 <= row['a'] < row['b'] <= 10000000 and
                    row['b']-row['a'] <= 1024, 'Block domain differs')
            require(row['count'] <= row['b']-row['a'] and
                    row['moment'] < 100000000000000, 'Packed applicability differs')
            rows.append(row)
            endpoint = (row['b'], row['lower_b'], row['upper_b'])
    require(len(rows) == 13398 and endpoint == FINAL, 'Exact full-range endpoints required')
    args.out.mkdir(parents=True)
    modules = []
    for start in range(0, len(rows), GROUP):
        group = rows[start:start+GROUP]
        number = start//GROUP
        module = 'ButheThetaGrid' + format(number, '03d')
        namespace = 'ButheRepair.ThetaGrid.Chunk' + format(number, '03d')
        text = HEADER + 'import ButhePackedGrid' + format(number, '03d') + '\n'
        text += 'import ThetaBlockSource\nset_option maxHeartbeats 0\n'
        text += 'set_option maxRecDepth 1000000\nnamespace ' + namespace + '\n'
        text += 'open ButheRepair.BlockChain\n\n'
        names = []
        for index, row in enumerate(group, start):
            name = 'cell_' + format(index, '05d')
            names.append(name)
            text += 'theorem ' + name + ' :\n    ' + segment_type(row, row) + ' := by\n'
            text += '  exact source_step (k := ' + str(row['count']) + ') '
            text += '(m := ' + str(row['moment']) + ') (by decide +kernel) '
            text += 'ButheRepair.PackedGrid.block_' + format(index, '05d') + '\n'
        text += '\ntheorem segment :\n    ' + segment_type(group[0], group[-1]) + ' :=\n  '
        text += joined(names) + '\n\n#print axioms segment\nend ' + namespace + '\n'
        path = args.out/(module+'.lean')
        path.write_text(text)
        modules.append({'module': module, 'source': str(path.resolve()),
                        'sha256': sha(path), 'first_index': start, 'count': len(group)})
    text = HEADER + ''.join('import ' + row['module'] + '\n' for row in modules)
    text += 'namespace ButheRepair.ThetaGrid\nopen ButheRepair.BlockChain\n'
    text += 'theorem full_segment :\n    ' + segment_type(rows[0], rows[-1]) + ' :=\n  '
    text += joined(['Chunk'+format(i, '03d')+'.segment' for i in range(len(modules))])
    text += '\n#print axioms full_segment\nend ButheRepair.ThetaGrid\n'
    path = args.out/'ButheThetaGridFull.lean'
    path.write_text(text)
    manifest = {'status': 'GENERATED_SOURCE_NOT_PROOF_ACCEPTANCE',
                'grid_sha256': GRID_SHA256, 'generator_sha256': sha(Path(__file__)),
                'cell_count': len(rows), 'chunk_count': len(modules),
                'modules': modules, 'full_module': {'module': path.stem,
                'source': str(path.resolve()), 'sha256': sha(path)},
                'python_optimize': sys.flags.optimize,
                'initial': list(INITIAL), 'final': list(FINAL)}
    (args.out/'MANIFEST.json').write_text(json.dumps(manifest, indent=2)+'\n')
    print('GENERATED', len(rows), 'cells;', len(modules), 'chunks; compilation required')


if __name__ == '__main__':
    main()

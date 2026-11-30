#!/usr/bin/python3
"""Generate focused Lake source groups from the exact final application map.

This registers sources; it is not a claim that a Lake build has been executed.
The source-cold modular reproducer remains the recorded build evidence.
"""
import argparse
import collections
import hashlib
import json
from pathlib import Path


def need(value, message):
    if not value:
        raise ValueError(message)


GROUPS = {
    '.': 'Solution',
    'pv/lean': 'ButheRepairThetaSource',
    'pv/generated/theta_trace': 'ButheRepairThetaTraces',
    'pv/generated/theta_post': 'ButheRepairThetaPost',
    'pv/generated/theta_signed': 'ButheRepairThetaSigned',
    'pv/moments/lean': 'ButheRepairMoments',
    'pv/logs/lean': 'ButheRepairLogs',
    'analytic': 'ButheRepairAnalytic',
    'analytic/packed-grid': 'ButheRepairPackedGrid',
    'consumers': 'ButheRepairConsumers',
    'consumers/generated': 'ButheRepairFanNumerical',
    'integration': 'ButheRepairIntegration',
    'integration/theta-grid': 'ButheRepairThetaGrid'
}


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--manifest', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    groups = collections.defaultdict(list)
    prefix = Path('Solutions/ButheRepair.v1')
    for row in manifest['sources']:
        path = Path(row['file'])
        if not path.is_relative_to(prefix):
            continue
        relative = path.relative_to(prefix)
        directory = str(relative.parent)
        need(directory in GROUPS, 'Unregistered selected source directory ' + directory)
        need(relative.stem == row['module'], 'Unexpected nested module identity')
        groups[directory].append(row['module'])
    need(groups['.'] == ['Solution'], 'Canonical Solution root absent')
    text = [
        '# Focused registration of the frozen final source-map application modules.',
        '# Build evidence: reproduction/reproduce_all_v2.py, not an unrecorded Lake run.',
        'name = "ButheRepair"', 'version = "0.1.0"',
        'moreLeanArgs = ["-j1"]', 'defaultTargets = ["Solution"]', '',
        '[[require]]', 'name = "RHFrontier"', 'path = "../RHFrontier.v1"', '',
        '# Packed sieve/count and the independent scalar grammar are reused directly.',
        '[[require]]', 'name = "RamanujanSourcePV"', 'path = "../RamanujanSourcePV.v1"'
    ]
    for directory in GROUPS:
        names = sorted(groups[directory])
        need(len(names) == len(set(names)), 'Repeated selected module')
        text.extend(['', '[[lean_lib]]', 'name = ' + json.dumps(GROUPS[directory]),
                     'srcDir = ' + json.dumps(directory), 'roots = ' + json.dumps(names)])
    text.extend([
        '', '# Optional finite adversarial source checks; outside final theorem imports.',
        '[[lean_lib]]', 'name = "ButheRepairMomentMutationTests"',
        'srcDir = "pv/moments/lean"', 'roots = ["ButheMomentMutationTests"]', ''
    ])
    need(not args.out.exists(), 'Fresh registration output required')
    args.out.write_text('\n'.join(text))
    print('REGISTERED_SOURCE_GROUPS_NOT_LAKE_BUILD', len(groups),
          sum(len(names) for names in groups.values()),
          hashlib.sha256(args.out.read_bytes()).hexdigest())


if __name__ == '__main__':
    main()

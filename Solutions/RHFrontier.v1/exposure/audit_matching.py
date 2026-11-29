#!/usr/bin/env python3
"""Independent mechanical arm/packet/closure matching audit, not source mathematics."""
from __future__ import annotations
import argparse
from pathlib import Path
from common import need, pin, read, save, sha

HERE = Path(__file__).resolve().parent


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--runtimes', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--attempt', type=int, default=3)
    p.add_argument('--require-fixtures', action='store_true')
    a = p.parse_args()
    prepared, protocol = read(a.runtimes), read(HERE / 'PROTOCOL.json')
    trials = prepared['trials']
    need(len(trials) == 32 and len({t['trial'] for t in trials}) == 32,
         'Trial population differs')
    by_task, common_files, generic_mounts, programs, arm_modules = {}, {}, None, None, {}
    runtime_hashes, fixture_rows = [], []
    forbidden = {'FapTaylorConsumers', 'FapTaylorSignedLog', 'PopulationAffineConsumers',
        'PopulationKernelFinal', 'PopulationGaussianEnvelope', 'BellottiWongPortfolio',
        'SignedPi', 'FinitePsiSourceFinal'}
    for t in trials:
        directory = Path(t['directory'])
        lock = read(Path(t['fixture_lock']))
        runtime = read(lock['runtime']['path'])
        need(sha(lock['runtime']['path']) == lock['runtime']['sha256'], 'Runtime changed')
        runtime_hashes.append(lock['runtime']['sha256'])
        packet = read(lock['packet_manifest']['path'])
        need(sha(lock['packet_manifest']['path']) == lock['packet_manifest']['sha256'],
             'Packet manifest changed')
        by_task.setdefault(t['task'], []).append((t['condition'], packet['files']['TASK.md']))
        for name in ['COMMON_FACTS.md', 'TOOLS_AND_CHECKPOINTS.md']:
            if name in common_files:
                need(common_files[name] == packet['files'][name], 'Different common packet bytes')
            common_files[name] = packet['files'][name]
        generic = [(r['target'], r['manifest']['sha256']) for r in runtime['mounts']
                   if r['role'] in ['generic', 'toolchain', 'literature']]
        need(generic_mounts is None or generic_mounts == generic, 'Generic/corpus mounts differ')
        generic_mounts = generic
        support = Path(next(r['source'] for r in runtime['mounts'] if r['role'] == 'source_pv'))
        exposure = read(support / 'EXPOSURE.json')
        actual_programs = {r['file']: sha(support / r['file']) for r in exposure['shared_sources']}
        need(programs is None or actual_programs == programs, 'Actual C source differs between arms')
        programs = actual_programs
        modules = set(exposure['application_modules'])
        need(not (modules & forbidden), 'Target-answer module leaked into selected ancestors')
        need(t['condition'] not in arm_modules or modules == arm_modules[t['condition']],
             'Condition support differs by task')
        arm_modules[t['condition']] = modules
        for filename in ['FLAT_FACTS.json', 'FLAT_FACTS.txt', 'TERM_NODES.json']:
            key = 'support/' + filename
            value = sha(support / filename)
            need(key not in common_files or common_files[key] == value, 'Mathematical bytes differ')
            common_files[key] = value
        if a.require_fixtures:
            path = directory / ('PREFLIGHT-normal-v' + str(a.attempt) + '.json')
            receipt = read(path)
            need(receipt['status'] == 'PASS_EXACT_RH_FRONTIER_ASSIGNED_RUNTIME_AND_NATIVE_ISOLATION'
                 and receipt['runtime_sha256'] == lock['runtime']['sha256'] and
                 receipt['packet_manifest_sha256'] == lock['packet_manifest']['sha256'] and
                 receipt['controller_sha256'] == sha(HERE / 'native_trial.py'),
                 'Actual final assigned-runtime fixture mismatch')
            fixture_rows.append(pin(path))
    for task, entries in by_task.items():
        need(len(entries) == 4 and {arm for arm, _ in entries} == set(protocol['conditions'])
             and len({value for _, value in entries}) == 1, 'Task not exactly matched: ' + task)
    need(not arm_modules['A_flat'] and arm_modules['B_named'] == arm_modules['C_network']
         and arm_modules['C_network'] < arm_modules['D_source_PV'], 'Wrong object intervention')
    kernel = arm_modules['C_network']
    need(not any(n.startswith('GoldbachDirect') or any(s in n for s in
        ['MomentSource', 'MomentAST', 'MomentExecution', 'ScalarHost']) for n in kernel),
        'Source execution proof support leaked into control')
    optimization = []
    if a.require_fixtures:
        for t in trials[:4]:
            for mode in ['O', 'OO']:
                path = Path(t['directory']) / ('PREFLIGHT-' + mode + '-v' + str(a.attempt) + '.json')
                row = read(path)
                need(row['status'] == 'PASS_EXACT_RH_FRONTIER_ASSIGNED_RUNTIME_AND_NATIVE_ISOLATION'
                     and row['controller_sha256'] == sha(HERE / 'native_trial.py'),
                     'Actual optimization fixture missing')
                optimization.append(pin(path))
    save(a.out, {'status': 'PASS_MECHANICAL_MATCHING_ACTUAL_FIXTURES' if a.require_fixtures else
            'PASS_MECHANICAL_MATCHING_FIXTURES_PENDING', 'protocol': pin(HERE / 'PROTOCOL.json'),
        'runtimes': pin(a.runtimes), 'runtime_sha256s': runtime_hashes,
        'common_byte_hashes': common_files, 'common_programs': programs,
        'per_arm_object_counts': {n: len(v) for n, v in arm_modules.items()},
        'D_only_modules': sorted(arm_modules['D_source_PV'] - kernel),
        'assigned_runtime_fixtures': fixture_rows, 'optimization_fixtures': optimization,
        'new_population_source_PV_exposed': False, 'selected_PV_algorithm': 'original Fap moments',
        'mathematical_acceptance_inferred': False, 'model_calls': 0})
    print('PASS_MATCHING_NO_INFERENCE')


if __name__ == '__main__':
    main()

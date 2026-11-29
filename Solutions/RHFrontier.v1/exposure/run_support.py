#!/usr/bin/env python3
"""Run frozen-order bounded fixtures/trials with exact evidence and resource gates."""
from __future__ import annotations
import argparse
import base64
from collections import deque
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading
import time
from common import need, pin, read, save, sha

HERE = Path(__file__).resolve().parent
DATA = Path('/data/ivy-rh-frontier-20261128')


def available_ram():
    return 1024 * int(next(line.split()[1] for line in Path('/proc/meminfo').read_text().splitlines()
                           if line.startswith('MemAvailable:')))


def directory_bytes(root):
    result = subprocess.run(['/usr/bin/du', '-sb', str(root)], capture_output=True, text=True)
    need(result.returncode == 0, 'Actual owned-directory disk measurement failed')
    return int(result.stdout.split()[0])


def launch(lock, fixture, slot, label, optimization):
    directory = lock.parent
    need(available_ram() >= (256 + 64) * 2**30, 'Host RAM reserve unavailable')
    free = shutil.disk_usage(DATA).free
    need(free >= 300 * 2**30, 'Host disk admission unavailable')
    need(directory_bytes(DATA) < 300 * 2**30, 'Study aggregate retained bytes exceed scratch budget')
    unit = 'ivy-rh-frontier-' + label.replace('_', '-').lower()
    cores = list(range(32 + slot * 4, 36 + slot * 4))
    need(set(cores) <= os.sched_getaffinity(0), 'Assigned CPU affinity unavailable')
    command = ['systemd-run', '--user', '--unit=' + unit, '--collect', '--wait', '--pipe',
               '-p', 'MemoryMax=64G', '-p', 'MemorySwapMax=0', '-p', 'CPUQuota=400%']
    if os.environ.get('CODEX_HOME'):
        command.append('--setenv=CODEX_HOME=' + os.environ['CODEX_HOME'])
    command += ['--setenv=PATH=' + os.environ['PATH'], '--setenv=PYTHONDONTWRITEBYTECODE=1',
        '/usr/bin/taskset', '-c', ','.join(map(str, cores)), sys.executable,
        str(HERE / 'bounded_entry.py'), '--lock', str(lock), '--receipt',
        str(directory / (label + '.RESOURCES.json')), '--optimization', str(optimization)]
    if fixture:
        command.append('--fixture')
    record = {'command': command, 'unit': unit, 'cpus': cores,
        'available_RAM_at_admission_bytes': available_ram(), 'free_disk_at_admission_bytes': free,
        'start_unix': time.time(), 'adapter': pin(HERE / 'native_trial.py'),
        'lock': pin(lock), 'fixture': fixture}
    save(directory / (label + '.LAUNCH.json'), record)
    started = time.monotonic()
    with (directory / (label + '.stdout')).open('xb') as out, \
            (directory / (label + '.stderr')).open('xb') as err:
        result = subprocess.run(command, stdout=out, stderr=err)
    record.update(returncode=result.returncode, wall_seconds=time.monotonic() - started,
        retained_trial_disk_bytes=directory_bytes(directory),
        stdout=pin(directory / (label + '.stdout')), stderr=pin(directory / (label + '.stderr')))
    save(directory / (label + '.EXECUTION.json'), record)
    need(result.returncode == 0, 'Preserved failed bounded process: ' + label)


def accept_fixture(lock_path, destination):
    lock = read(lock_path)
    out = Path(lock['out'])
    result = read(out / 'result.json')
    need(result.get('mode') == 'NOAUTH_FINAL_CONFIG_FIXTURE', 'Not a no-auth fixture')
    need(result.get('credentials_mounted_in_worker') is False and
         result.get('private_reasoning_collected') is False, 'Runtime boundary failed')
    need(result.get('mechanical_submission_gate_passed') is True and
         result.get('artifact_export', {}).get('consistent') is True, 'Fixture export failed')
    need(result.get('stop_reason') is None and not result.get('infrastructure_error'),
         'Incomplete actual fixture')
    files = {r['path']: r for r in result['artifact_export']['files']}
    need('PROOF_IMPORTS.json' in files, 'Actual proof/C evidence missing')
    proof_path = out / 'submission/PROOF_IMPORTS.json'
    need(sha(proof_path) == files['PROOF_IMPORTS.json']['sha256'], 'Changed fixture evidence')
    proof = read(proof_path)
    need(proof['status'] == 'PASS_ACTUAL_ASSIGNED_PROOF_AND_C_EXECUTION' and
         proof['mode'] == lock['condition'], 'Actual proof/C manipulation failed')
    need(all(r['accepted'] for r in proof['proof_checks'] + proof['physical_C_checks']),
         'A child fixture route failed')
    bodies = []
    for item in read(out / 'executor/transport.json'):
        message = item.get('message', {})
        params = message.get('params', {})
        if item.get('direction') == 'from_executor' and message.get('method') == 'process/output' \
                and params.get('stream') == 'stdout':
            bodies.append(base64.b64decode(params['chunk'], validate=True))
    probes = []
    for line in b''.join(bodies).splitlines():
        try:
            value = __import__('json').loads(line)
        except (ValueError, UnicodeDecodeError):
            continue
        if isinstance(value, dict) and 'host_absent' in value:
            probes.append(value)
    need(len(probes) == 1, 'Actual worker isolation probe missing')
    probe = probes[0]
    need(all(probe.get(k) is True for k in ['host_absent', 'controller_canary_absent',
        'auth_absent', 'genericLean_available']), 'Actual isolated runtime probe failed')
    need(probe['pid_namespace'] != os.readlink('/proc/self/ns/pid') and
         probe['net_namespace'] != os.readlink('/proc/self/ns/net'), 'Namespace isolation failed')
    receipt = {'status': 'PASS_EXACT_RH_FRONTIER_ASSIGNED_RUNTIME_AND_NATIVE_ISOLATION',
        'runtime_sha256': lock['runtime']['sha256'],
        'packet_manifest_sha256': lock['packet_manifest']['sha256'],
        'controller_sha256': sha(HERE / 'native_trial.py'), 'fixture_lock': pin(lock_path),
        'backend_result': pin(out / 'result.json'), 'proof_C_receipt': pin(proof_path),
        'fixture_support_sha256': {n: sha(HERE / n)
                                  for n in ['proof_fixture.py', 'fixture_worker.py']},
        'actual_worker_probe': probe, 'packages': proof['packages'], 'model_calls': 0}
    if destination.exists():
        need(read(destination) == receipt, 'Prior accepted fixture no longer matches actual evidence')
    else:
        save(destination, receipt)
    return destination


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--runtimes', type=Path, required=True)
    p.add_argument('--fixture-only', action='store_true')
    p.add_argument('--optimization', type=int, choices=[0, 1, 2], default=0)
    p.add_argument('--first', type=int, default=32)
    p.add_argument('--jobs', type=int, default=4)
    p.add_argument('--attempt', type=int, default=1)
    p.add_argument('--readiness', type=Path)
    p.add_argument('--preflight-attempt', type=int, default=3)
    a = p.parse_args()
    need(1 <= a.first <= 32 and 1 <= a.jobs <= 4 and a.attempt >= 1, 'Trial/concurrency bound')
    need(a.fixture_only or a.readiness is not None, 'Concrete root readiness required')
    need(a.fixture_only or a.optimization == 0, 'Research optimization condition is fixed')
    prepared = read(a.runtimes)
    need(prepared['status'] == 'PASS_FROZEN32_MATCHED_RUNTIMES_NO_INFERENCE', 'Unfrozen runtimes')
    pending = deque(prepared['trials'][:a.first])
    gate = threading.Lock()
    mode = 'normal' if not a.optimization else 'O' * a.optimization

    def wave(slot):
        results = []
        while True:
            with gate:
                if not pending:
                    break
                trial = pending.popleft()
            directory = Path(trial['directory'])
            label = ('fixture-' + mode if a.fixture_only else 'research') + '-v' + str(a.attempt)
            accepted_path = directory / ('PREFLIGHT-' + mode + '-v' + str(a.attempt) + '.json')
            if a.fixture_only and accepted_path.exists():
                prior = read(accepted_path)['fixture_lock']
                need(sha(prior['path']) == prior['sha256'], 'Prior fixture lock changed')
                accept_fixture(Path(prior['path']), accepted_path)
                results.append({'trial': trial['trial'], 'status': 'PASS_RECHECKED_NOAUTH_FIXTURE',
                                'preflight': pin(accepted_path)})
                print(results[-1]['trial'], results[-1]['status'], flush=True)
                continue
            lock = read(Path(trial['fixture_lock']))
            lock['out'] = str(directory / label)
            if not a.fixture_only:
                preflight = directory / ('PREFLIGHT-normal-v' + str(a.preflight_attempt) + '.json')
                need(preflight.is_file(), 'Actual exact-runtime fixture required')
                protocol = read(HERE / 'PROTOCOL.json')
                lock.update(fixture=False, preflight=pin(preflight),
                    model=protocol['model']['alias'], effort=protocol['model']['reasoning_effort'],
                    resources=protocol['budgets'], readiness_review=pin(a.readiness),
                    corpus_freeze=prepared['support'])
            path = directory / (label.upper() + '.LOCK.json')
            save(path, lock)
            try:
                launch(path, a.fixture_only, slot, trial['trial'] + '-' + label, a.optimization)
                if a.fixture_only:
                    accepted = accept_fixture(path, directory / ('PREFLIGHT-' + mode +
                                              '-v' + str(a.attempt) + '.json'))
                    results.append({'trial': trial['trial'], 'status': 'PASS_NOAUTH_FIXTURE',
                                    'preflight': pin(accepted)})
                else:
                    result = read(Path(lock['out']) / 'result.json')
                    results.append({'trial': trial['trial'],
                        'status': 'EXECUTED_REQUIRES_INDEPENDENT_MATHEMATICAL_SCORING',
                        'result': pin(Path(lock['out']) / 'result.json'),
                        'stop_reason': result.get('stop_reason'),
                        'mechanical_submission_gate_passed': result.get('mechanical_submission_gate_passed')})
            except Exception as error:
                results.append({'trial': trial['trial'], 'status': 'FAILED_PRESERVED',
                                'error': str(error), 'lock': pin(path)})
            print(results[-1]['trial'], results[-1]['status'], flush=True)
        return results

    with ThreadPoolExecutor(max_workers=a.jobs) as pool:
        records = [r for group in pool.map(wave, range(a.jobs)) for r in group]
    destination = a.runtimes.parent / ((('FIXTURES-' + mode) if a.fixture_only else 'TRIALS') +
                                      '-first' + str(a.first) + '-v' + str(a.attempt) + '.json')
    save(destination, {'status': 'RECORDED_ALL_REQUESTED_EXECUTIONS_NO_MATHEMATICAL_SUCCESS_INFERRED',
        'runtimes': pin(a.runtimes), 'fixture_only': a.fixture_only, 'optimization': a.optimization,
        'trials': records, 'all_processes_passed': all(r['status'] != 'FAILED_PRESERVED' for r in records)})


if __name__ == '__main__':
    main()

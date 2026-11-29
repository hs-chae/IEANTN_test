#!/usr/bin/env python3
"""Resume untouched frozen trials after reconciling surviving bounded children.

This does not retry a trial, change a packet, or increase any trial budget.
"""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time
from common import need, pin, read, save, sha

HERE = Path(__file__).resolve().parent

def unit_state(unit):
    p = subprocess.run(['systemctl', '--user', 'show', unit,
        '--property=ActiveState,SubState,MainPID,Result,ExecMainStatus,ExecMainCode'],
        capture_output=True, text=True)
    need(p.returncode == 0, 'Cannot reconcile original systemd unit: ' + unit)
    return dict(line.split('=', 1) for line in p.stdout.splitlines() if '=' in line)

def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--runtimes', type=Path, required=True)
    p.add_argument('--interruption', type=Path, required=True)
    p.add_argument('--readiness', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--check-only', action='store_true')
    a = p.parse_args()
    prepared = read(a.runtimes)
    interrupted = read(a.interruption)
    need(interrupted['prior_controller_exit_code'] == 143, 'Unexpected recovery case')
    need(interrupted['active_ordinals'] == [9, 10, 11, 12], 'Changed live prefix')
    need(interrupted['unstarted_ordinals'] == list(range(13, 33)), 'Changed pending suffix')
    need(len(prepared['trials']) == 32, 'Not the complete original frozen order')
    for row in interrupted['trials'][:12]:
        directory = Path(row['directory'])
        need(sha(directory / 'RESEARCH-V1.LOCK.json') == row['lock_sha256'],
             'Original active/completed lock changed')
        launch = read(directory / (row['trial'] + '-research-v1.LAUNCH.json'))
        need(sha(HERE / 'native_trial.py') == launch['adapter']['sha256'],
             'Native adapter changed since original launch')
    for row in prepared['trials'][12:]:
        directory = Path(row['directory'])
        need(not list(directory.glob('*research-v1.LAUNCH.json')) and
             not (directory / 'RESEARCH-V1.LOCK.json').exists() and
             not (directory / 'research-v1').exists(), 'Pending trial was already started')
    initial = {'status': 'PASS_IDENTICAL_FROZEN_PREFIX_AND_UNSTARTED_SUFFIX',
        'original_runtimes': pin(a.runtimes), 'interruption': pin(a.interruption),
        'readiness': pin(a.readiness), 'controller_source': pin(Path(__file__)),
        'runner_source': pin(HERE / 'run_support.py'), 'will_resume_ordinals': list(range(13, 33)),
        'no_retries': True, 'wait_for_original_active_children': [9, 10, 11, 12]}
    a.out.mkdir(exist_ok=True)
    save(a.out / ('CHECK_ONLY.json' if a.check_only else 'INITIAL.json'), initial)
    if a.check_only:
        print(initial['status'], flush=True)
        return
    start = time.monotonic()
    observation = 0
    while True:
        states = []
        for row in interrupted['trials'][8:12]:
            states.append({'trial': row['trial'], 'state': unit_state(row['unit'])})
        observation += 1
        save(a.out / ('OBSERVATION-%05d.json' % observation),
             {'unix': time.time(), 'units': states})
        if all(row['state']['ActiveState'] == 'inactive' for row in states):
            break
        need(time.monotonic() - start < 2400, 'Original children did not drain; no new calls')
        time.sleep(10)
    reconciled = []
    for row in interrupted['trials'][8:12]:
        directory = Path(row['directory'])
        result = directory / 'research-v1/result.json'
        resource = directory / (row['trial'] + '-research-v1.RESOURCES.json')
        need(result.is_file() and resource.is_file(), 'Original bounded child lacks final evidence')
        state = unit_state(row['unit'])
        need(read(resource)['returncode'] == 0,
             'Unresolved actual bounded child failure; do not silently continue')
        record = {'status': 'ORIGINAL_CHILD_RECONCILED_AFTER_CONTROLLER_SIGTERM',
            'unit': row['unit'], 'state': state, 'result': pin(result), 'resources': pin(resource),
            'original_launch': pin(directory / (row['trial'] + '-research-v1.LAUNCH.json')),
            'controller_returncode_reconstructed': False, 'retry': False}
        save(directory / (row['trial'] + '-research-v1.RECOVERED_COMPLETION.json'), record)
        reconciled.append(record)
    save(a.out / 'ORIGINAL_CHILDREN_RECONCILED.json', {'status': 'PASS_FOUR_ORIGINAL_CHILDREN_DRAINED',
        'children': reconciled})
    suffix = dict(prepared)
    suffix['trials'] = prepared['trials'][12:]
    suffix['recovery'] = initial
    resume_plan = a.out / 'UNCHANGED_PENDING_13_32.json'
    save(resume_plan, suffix)
    command = [sys.executable, str(HERE / 'run_support.py'), '--runtimes', str(resume_plan),
        '--jobs', '4', '--first', '20', '--attempt', '1', '--preflight-attempt', '3',
        '--readiness', str(a.readiness)]
    save(a.out / 'CONTINUATION_COMMAND.json', {'command': command,
        'source_identity': pin(HERE / 'run_support.py'), 'same_conditions': True})
    with (a.out / 'pending.stdout').open('xb') as out, (a.out / 'pending.stderr').open('xb') as err:
        result = subprocess.run(command, stdout=out, stderr=err)
    save(a.out / 'RESULT.json', {'returncode': result.returncode, 'command': command,
        'no_primary_retries': True, 'stdout': pin(a.out / 'pending.stdout'),
        'stderr': pin(a.out / 'pending.stderr')})
    need(result.returncode == 0, 'Pending controller failed; inspect preserved evidence')

if __name__ == '__main__':
    main()

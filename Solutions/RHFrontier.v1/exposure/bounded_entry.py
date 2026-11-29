#!/usr/bin/env python3
"""Record final cgroup peak/events while the bounded service is still alive."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import subprocess
import resource
import sys
import threading
import time
from common import need, pin, save


def events(path):
    return {line.split()[0]: int(line.split()[1]) for line in path.read_text().splitlines()}


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--lock', type=Path, required=True)
    p.add_argument('--receipt', type=Path, required=True)
    p.add_argument('--optimization', type=int, choices=[0, 1, 2], default=0)
    p.add_argument('--fixture', action='store_true')
    a = p.parse_args()
    relative = Path('/proc/self/cgroup').read_text().strip().split('::')[1].lstrip('/')
    cg = Path('/sys/fs/cgroup') / relative
    need(cg.is_relative_to('/sys/fs/cgroup') and (cg / 'memory.current').is_file(),
         'Actual cgroup accounting required')
    before = events(cg / 'memory.events')
    command = [sys.executable, *(['-' + 'O' * a.optimization] if a.optimization else []),
        str(Path(__file__).with_name('native_trial.py')), '--lock', str(a.lock),
        '--python-optimization', str(a.optimization), *(['--fixture'] if a.fixture else [])]
    samples, done = [], threading.Event()

    def sample():
        while not done.is_set():
            samples.append(int((cg / 'memory.current').read_text()))
            done.wait(0.1)

    monitor = threading.Thread(target=sample, daemon=True)
    monitor.start()
    started = time.monotonic()
    result = subprocess.run(command, env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'))
    elapsed = time.monotonic() - started
    done.set()
    monitor.join()
    after = events(cg / 'memory.events')
    exact_peak = cg / 'memory.peak'
    child_rss = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024
    save(a.receipt, {'status': 'ACTUAL_BOUNDED_EXECUTION_RESOURCE_RECEIPT',
        'command': command, 'lock': pin(a.lock), 'returncode': result.returncode,
        'wall_seconds_including_pin_checks': elapsed, 'cgroup': str(cg),
        'actual_maximum_child_process_RSS_bytes': child_rss,
        'kernel_cgroup_peak_RAM_bytes': int(exact_peak.read_text()) if exact_peak.exists() else None,
        'sampled_cgroup_RAM_max_bytes': max(samples),
        'cgroup_sample_period_seconds': 0.1,
        'aggregate_peak_limitation': None if exact_peak.exists() else
            'This kernel exposes no memory.peak counter. Sampled aggregate maximum is a '
            'lower bound; maximum child RSS is actual Linux RUSAGE_CHILDREN accounting.',
        'memory_max': (cg / 'memory.max').read_text().strip(),
        'memory_swap_max': (cg / 'memory.swap.max').read_text().strip(),
        'CPU_max': (cg / 'cpu.max').read_text().strip() if (cg / 'cpu.max').exists() else None,
        'CPU_enforcement': 'Four-core inherited affinity; requested systemd CPUQuota additionally '
            'observable only when this user cgroup exposes cpu.max',
        'CPU_affinity': sorted(os.sched_getaffinity(0)),
        'memory_events_before': before, 'memory_events_after': after,
        'OOM_event_delta': {k: after[k] - before.get(k, 0) for k in ['oom', 'oom_kill']},
        'scope': 'Actual child RSS, aggregate cgroup samples, and OOM events; no inferred exact '
                 'aggregate peak when the kernel lacks that counter'})
    return result.returncode


if __name__ == '__main__':
    raise SystemExit(main())

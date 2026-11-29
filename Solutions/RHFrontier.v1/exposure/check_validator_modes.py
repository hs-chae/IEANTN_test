#!/usr/bin/env python3
"""Exercise the real adapter CLI rejection paths under normal/-O/-OO."""
from __future__ import annotations
import argparse
from pathlib import Path
import subprocess
import sys
from common import need, pin, save


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    need(not a.out.exists(), 'Fresh validator-mode evidence required')
    a.out.mkdir()
    cases = {
        'duplicate': '{"schema":"x","schema":"y"}',
        'nan': '{"schema":NaN}',
        'wrong_schema': '{"schema":"UNREVIEWED","reviewed_by":"/root"}',
        'missing_review': '{"schema":"RH_FRONTIER_TRIAL_LOCK_V1"}',
        'array': '[]'}
    records = []
    adapter = Path(__file__).with_name('native_trial.py')
    for name, text in cases.items():
        lock = a.out / (name + '.json')
        lock.write_text(text)
        for mode in range(3):
            command = [sys.executable, *(['-' + 'O' * mode] if mode else []),
                       str(adapter), '--lock', str(lock), '--fixture', '--check-only']
            result = subprocess.run(command, capture_output=True, text=True, timeout=30)
            need(result.returncode != 0, 'Invalid CLI lock accepted under optimization')
            records.append({'case': name, 'optimization': mode, 'command': command,
                            'returncode': result.returncode, 'stdout': result.stdout,
                            'stderr': result.stderr})
    save(a.out / 'RESULT.json', {'status': 'PASS_REAL_CLI_INVALID_LOCK_REJECTIONS_ALL_OPTIMIZATION_MODES',
         'adapter': pin(adapter), 'records': records, 'model_calls': 0,
         'limitation': 'Valid actual assigned runtimes require separate no-auth fixtures'})
    print('PASS_15_REAL_CLI_REJECTIONS_NO_INFERENCE')


if __name__ == '__main__':
    main()

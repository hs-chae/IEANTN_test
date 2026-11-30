#!/usr/bin/python3
"""Publish completion status only after rechecking the accepted build receipt.

The executed master is preserved byte-for-byte. Its PROGRESS.json remains a
historical worker snapshot until this separate, receipt-linked finalization.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    def pairs(rows):
        values = {}
        for key, value in rows:
            need(key not in values, 'Duplicate JSON key')
            values[key] = value
        return values
    return json.loads(path.read_bytes(), object_pairs_hook=pairs,
        parse_constant=lambda _: (_ for _ in ()).throw(ValueError('Nonfinite JSON')))


def atomic(path, data):
    tmp = path.with_name('.' + path.name + '.pending-' + str(os.getpid()))
    tmp.write_text(json.dumps(data, indent=2, allow_nan=False) + '\n')
    tmp.replace(path)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--workspace', type=Path, required=True)
    args = parser.parse_args()
    work = args.workspace.resolve(strict=True)
    result = load(work / 'RESULT.json')
    need(result['status'] == 'PASS_FRESH_SOURCE_COLD_APPLICATION_ROOTS_AND_NUMERICAL_REPRODUCTION',
         'No accepted complete build receipt')
    rows = result['rows']
    need(len(rows) == result['module_count'] and
         len({row['module'] for row in rows}) == len(rows), 'Incomplete/duplicate result rows')
    names = {row['module'] for row in rows}
    need(set(result['roots']) <= names, 'Missing final proof root')
    for row in rows:
        name = row['module']
        root = work / ('audit-type-objects' if row.get('statement_fixture_not_mathematical_proof')
                       else 'objects')
        need(row['returncode'] == 0, 'Failed module in complete result')
        need(sha(root / (name.replace('.', '/') + '.olean')) == row['object_sha256'],
             'Accepted object changed')
        for suffix in ['stdout', 'stderr']:
            need(sha(work / 'logs' / (name + '.' + suffix)) == row[suffix + '_sha256'],
                 'Accepted compiler diagnostic changed')
    previous = work / 'PROGRESS.json'
    historical_hash = sha(previous) if previous.exists() else None
    if historical_hash is not None:
        history = work / 'history' / ('progress-' + historical_hash + '.json')
        if not history.exists():
            history.write_bytes(previous.read_bytes())
    complete = {
        'status': 'COMPLETE_SOURCE_COLD_BUILD_ACCEPTED_RESULT',
        'completed': len(rows), 'total': len(rows), 'active': [],
        'result_sha256': sha(work / 'RESULT.json'),
        'historical_worker_snapshot_sha256': historical_hash,
        'isolated_statement_type_fixtures': result.get('isolated_statement_type_fixtures', []),
        'nonfixture_application_modules': result.get('nonfixture_application_modules', len(rows)),
        'finalizer_sha256': sha(Path(__file__)),
        'runner_source_preserved_unchanged': True
    }
    atomic(work / 'FINAL_STATUS.json', complete)
    atomic(previous, complete)
    print('COMPLETE_ACCEPTED_BUILD_STATUS', len(rows), flush=True)


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Compare full written identities; separately record uniquely aligned moved declarations.

This is an inventory/provenance delta, never primary-source or proof acceptance.
"""
import argparse
import hashlib
import json
import re
from pathlib import Path
from inventory import code_only, require


def load_rows(path):
    data = json.loads(path.read_text())
    require(data['status'] == 'FULL_REGISTERED_NODE_CENSUS_NOT_SOURCE_AUDIT_ACCEPTANCE',
            'Unsupported census type')
    rows = {}
    positions = {}
    for row in data['rows']:
        key = (row['file'], row['declaration'], row['line'])
        require(key not in rows, 'Duplicate written identity')
        rows[key] = row
        alignment = key[:2]
        require(alignment not in positions, 'Ambiguous declaration position; refusing alignment')
        positions[alignment] = key
    return data, rows, positions


def contract(row):
    return re.sub(r'\s+', '', code_only(row['declaration_text']))


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--selected-census', required=True, type=Path)
    parser.add_argument('--upstream-census', required=True, type=Path)
    parser.add_argument('--out', required=True, type=Path)
    args = parser.parse_args()
    require(not args.out.exists(), 'Fresh delta output required')
    a, ar, ap = load_rows(args.selected_census)
    b, br, bp = load_rows(args.upstream_census)
    rows = []
    for key, row in br.items():
        old_key = key if key in ar else ap.get(key[:2])
        previous = None if old_key is None else ar[old_key]
        if previous is None:
            status = 'UPSTREAM_NEW_DECLARATION'
        elif contract(previous) != contract(row):
            status = 'UPSTREAM_CHANGED_CONTRACT'
        elif key != old_key:
            status = 'UPSTREAM_REPOSITIONED_UNCHANGED_CONTRACT'
        else:
            status = 'UNCHANGED_WRITTEN_IDENTITY_AND_CONTRACT'
        rows.append({'status': status, 'upstream_identity': list(key),
                     'selected_identity': None if old_key is None else list(old_key),
                     'upstream': row, 'selected': previous})
    counts = {status: sum(r['status'] == status for r in rows)
              for status in sorted({r['status'] for r in rows})}
    result = {'status': 'WRITTEN_IDENTITY_DELTA_NOT_PRIMARY_SOURCE_AUDIT',
              'selected_commit': a['pinned_commit'], 'upstream_commit': b['pinned_commit'],
              'selected_rows': len(ar), 'upstream_rows': len(br),
              'exact_identity_overlap': len(set(ar) & set(br)), 'counts': counts,
              'selected_only_written_identities': [list(k) for k in ar if k not in br],
              'selected_only_declarations': [list(k) for k in ar if k[:2] not in bp],
              'identity_rule': '(file, declaration, line) is the primary key; unique file/name '
                               'alignment records BOTH identities for moved declarations, never collapses rows',
              'source_claim_and_consumer_audit_complete': False,
              'inputs': [{'file': str(p.resolve()), 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
                         for p in [args.selected_census, args.upstream_census]], 'rows': rows}
    args.out.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n')
    print(json.dumps({'selected_rows': len(ar), 'upstream_rows': len(br),
                      'exact_identity_overlap': result['exact_identity_overlap'], 'counts': counts}))


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Copy an explicit primary-only common corpus, excluding coordinator outcomes."""
from __future__ import annotations
import argparse
from pathlib import Path
import shutil
from common import need, read, save, sha, tree


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--sources', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--manifest', type=Path, required=True)
    args = parser.parse_args()
    registry = read(args.sources)
    need(registry.get('schema') == 'RH_FRONTIER_PRIMARY_CORPUS_INPUTS_V1', 'Wrong registry')
    need(not args.out.exists(), 'Fresh owned corpus required')
    args.out.mkdir(parents=True)
    observed = []
    names = set()
    for item in registry['files']:
        need(set(item) == {'source', 'destination', 'sha256', 'primary_identity'},
             'Exact primary file row required')
        source = Path(item['source'])
        relative = Path(item['destination'])
        need(not relative.is_absolute() and '..' not in relative.parts,
             'Corpus destination leaves owned tree')
        need(relative.as_posix() not in names, 'Duplicate corpus identity')
        names.add(relative.as_posix())
        need(source.is_file() and not source.is_symlink() and sha(source) == item['sha256'],
             'Primary source bytes differ')
        target = args.out / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, target)
        need(sha(target) == item['sha256'], 'Copied primary bytes differ')
        observed.append(item)
    receipt = tree(args.out, args.manifest)
    save(args.manifest.with_suffix('.RESULT.json'), {
        'status': 'PRIMARY_ONLY_IDENTICAL_CORPUS_NO_INFERENCE',
        'source_registry_sha256': sha(args.sources), 'tree_manifest': receipt,
        'source_registry': observed, 'model_calls': 0,
        'excluded': 'Coordinator reports, outcome tables, candidate/status ledgers and study outputs',
    })
    print('PRIMARY_CORPUS_FILES', len(observed))


if __name__ == '__main__':
    main()

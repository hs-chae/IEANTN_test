#!/usr/bin/env python3
"""Regenerate the unchanged N24 W4 numerical proposal and compact proof sources.

This generates untrusted data and source code, never proof or source-first PV
acceptance. The caller must kernel-check the complete resulting import closure.
Both original/derived directories are fresh and experiment-owned; no old proof
bank, cache, certificate or baseline source is modified or used as an output.
"""
import argparse
from pathlib import Path
import subprocess
import sys


def need(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    repository = args.repository.resolve(strict=True)
    project = repository / 'Solutions/RH080Next.v1'
    output = args.out.absolute()
    original = output.with_name(output.name + '-original-proposal')
    need(not output.exists() and not original.exists(), 'Fresh owned outputs required')
    output.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run([sys.executable, '-B', str(project / 'dual/produce_fft_dag_certificate.py'),
                    '--stages', '24', '--chunk-log', '13', '--pairs-per-module', '524288',
                    '--out', str(original)], check=True)
    subprocess.run([sys.executable, '-B', str(project /
                    'compact-proof-repair-v1/tools/derive_compact_candidate.py'),
                    '--candidate', str(original), '--out', str(output),
                    '--project-root', str(project), '--storage', 'hardlink'], check=True)
    print('UNCHANGED_W4_N24_SOURCE_AND_DATA_REGENERATED_NOT_PROOF_ACCEPTANCE', flush=True)


if __name__ == '__main__':
    main()

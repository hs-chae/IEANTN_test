#!/usr/bin/env python3
"""Regenerate the untrusted adaptive grid; Lean performs mathematical acceptance.

The source uses exact unsigned arithmetic and a sieve to propose records. Its
own source is not claimed verified. Matching a hash is reproducibility evidence,
not a replacement for the source-first numerical providers and Lean consumers.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

SOURCE_SHA256 = 'a48dab755ac71ef467e3c7949de8f71b09a1c8f87e0ed3a1d9bada3293c98c5a'
GRID_SHA256 = '0ab5f60c28d1f26e1fe176157afc550dff317f32d30520e96f35d1f1f7b66618'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(2**20), b''):
            digest.update(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--cc', default='gcc')
    args = parser.parse_args()
    source = args.repository/'Solutions/ButheRepair.v1/numerical/discover_theta_grid.c'
    require(source.is_file() and sha(source) == SOURCE_SHA256, 'Exact grid producer required')
    require(not args.out.exists(), 'A fresh output directory is required')
    cc = shutil.which(args.cc)
    require(cc is not None, 'C compiler does not exist')
    compiler = Path(cc).resolve()
    args.out.mkdir(parents=True)
    binary = args.out/'discover_theta_grid'
    command = [str(compiler), '-std=c11', '-O2', '-Wall', '-Wextra', str(source), '-o', str(binary)]
    compiled = subprocess.run(command, capture_output=True, text=True)
    (args.out/'compile.stdout').write_text(compiled.stdout)
    (args.out/'compile.stderr').write_text(compiled.stderr)
    require(compiled.returncode == 0 and binary.is_file(), 'C compilation failed')
    run_command = [str(binary)]
    started = time.monotonic()
    with (args.out/'run.stdout').open('xb') as out, (args.out/'run.stderr').open('xb') as err:
        result = subprocess.run(['/usr/bin/time', '-v', '-o', str(args.out/'time'),
                                 *run_command], cwd=args.out, stdout=out, stderr=err,
                                env=dict(os.environ, LC_ALL='C'))
    elapsed = time.monotonic()-started
    require(result.returncode == 0, 'Grid producer failed')
    require(not (args.out/'run.stderr').read_bytes(), 'Unexpected run diagnostic')
    grid = args.out/'blocks.csv'
    require(grid.is_file() and sha(grid) == GRID_SHA256, 'Exact full numerical grid differs')
    require(sha(source) == SOURCE_SHA256, 'Source changed during execution')
    rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',
                    (args.out/'time').read_text())
    receipt = {'status': 'PASS_DETERMINISTIC_GRID_REGENERATION_NOT_PROOF_ACCEPTANCE',
               'source_sha256': SOURCE_SHA256, 'grid_sha256': GRID_SHA256,
               'compiler': str(compiler), 'compiler_sha256': sha(compiler),
               'compiler_version': subprocess.check_output([str(compiler), '--version'], text=True),
               'compile_command': command, 'run_command': run_command,
               'binary_sha256': sha(binary), 'seconds': elapsed,
               'peak_RSS_KiB': int(rss[1]) if rss else None,
               'stdout_sha256': sha(args.out/'run.stdout'),
               'stderr_sha256': sha(args.out/'run.stderr'),
               'driver_sha256': sha(Path(__file__)), 'source_first_PV_claimed': False}
    temporary = args.out/'RESULT.tmp'
    temporary.write_text(json.dumps(receipt, indent=2)+'\n')
    temporary.replace(args.out/'RESULT.json')
    print(receipt['status'])


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Rebuild the Mathlib-only real-event geometry; this runner is not source-first PV."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(2**20), b''):
            digest.update(block)
    return digest.hexdigest()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    need(not args.out.exists(), 'Fresh output required')
    source = args.repository / 'Solutions/ButheRepair.v1/integration/ThetaEventGeometry.lean'
    context = json.loads(args.context.read_text())
    compiler = Path(context['compiler'])
    need(sha(compiler) == context['compiler_sha256'], 'Pinned compiler differs')
    original_hash = sha(source)
    args.out.mkdir(parents=True)
    copied = args.out / source.name
    copied.write_bytes(source.read_bytes())
    obj = args.out / 'ThetaEventGeometry.olean'
    env = dict(os.environ, LEAN_PATH=context['generic_lean_path'])
    command = [str(compiler), '-j1', '--root=' + str(args.out), '-o', str(obj), str(copied)]
    started = time.monotonic()
    with (args.out / 'stdout').open('xb') as stdout, (args.out / 'stderr').open('xb') as stderr:
        result = subprocess.run(
            ['/usr/bin/time', '-v', '-o', str(args.out / 'time'), *command],
            cwd=args.out, env=env, stdout=stdout, stderr=stderr)
    elapsed = time.monotonic() - started
    output = (args.out / 'stdout').read_text() + (args.out / 'stderr').read_text()
    need(result.returncode == 0 and obj.is_file(), 'Compiler did not accept geometry')
    need(not re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx', output), 'Rejected diagnostic')
    groups = re.findall(r'depends on axioms:\s*\[([^\]]*)\]', output, re.S)
    need(len(groups) == 6, 'All six geometry declarations must report axioms')
    for group in groups:
        need(set(x.strip() for x in group.split(',') if x.strip()) <=
             {'propext', 'Classical.choice', 'Quot.sound'}, 'Unexpected axiom')
    need(sha(source) == original_hash == sha(copied), 'Source changed during compilation')
    rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',
                    (args.out / 'time').read_text())
    receipt = {
        'status': 'PASS_FRESH_MATHLIB_ONLY_GEOMETRY_STANDARD_AXIOMS',
        'source': str(source), 'source_sha256': original_hash,
        'compiler_sha256': context['compiler_sha256'], 'context_sha256': sha(args.context),
        'command': command, 'seconds': elapsed, 'returncode': result.returncode,
        'peak_RSS_KiB': int(rss[1]) if rss else None,
        'object_sha256': sha(obj), 'stdout_sha256': sha(args.out / 'stdout'),
        'stderr_sha256': sha(args.out / 'stderr'), 'driver_sha256': sha(Path(__file__)),
        'application_objects_used': False, 'source_first_PV_claimed': False,
    }
    (args.out / 'RESULT.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print(receipt['status'], flush=True)


if __name__ == '__main__':
    main()

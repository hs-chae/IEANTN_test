#!/usr/bin/env python3
"""Describe existing pinned generic library caches; never import application objects."""
import argparse, hashlib, json, os, subprocess
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--mathlib', type=Path, required=True)
    parser.add_argument('--compiler', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    need(not args.output.exists(), 'fresh generic context output required')
    pins = json.loads(Path(__file__).with_name('dependencies.json').read_text())
    compiler = args.compiler.resolve()
    need(sha(compiler) == pins['compiler_sha256'], 'Lean compiler binary differs from pin')
    version = subprocess.run([str(compiler), '--version'], text=True, capture_output=True,
                             check=True).stdout.strip()
    need(version == pins['compiler_version'], 'Lean version differs from pin')
    root = args.mathlib.resolve()
    paths = []
    for item in pins['generic_dependencies']:
        path = root if item['name'] == 'mathlib' else root / '.lake/packages' / item['name']
        revision = subprocess.run(['git', '-C', str(path), 'rev-parse', 'HEAD'],
                                  text=True, capture_output=True, check=True).stdout.strip()
        need(revision == item['revision'], 'generic dependency revision differs: ' + item['name'])
        for arguments in [['diff', '--quiet'], ['diff', '--cached', '--quiet']]:
            result = subprocess.run(['git', '-C', str(path), *arguments])
            need(result.returncode == 0, 'tracked generic source changes: ' + item['name'])
        objects = path / '.lake/build/lib/lean'
        need(objects.is_dir(), 'build/download the pinned generic library cache first')
        paths.append(str(objects))
    value = {'compiler': str(compiler), 'compiler_sha256': pins['compiler_sha256'],
             'compiler_version': version, 'generic_lean_path': ':'.join(paths),
             'generic_dependencies': pins['generic_dependencies'],
             'status': 'PINNED_GENERIC_ARGUMENTS_ONLY_NOT_MATHEMATICAL_PROOF'}
    temporary = args.output.with_suffix(args.output.suffix + '.tmp')
    with temporary.open('x') as stream:
        json.dump(value, stream, indent=2)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, args.output)


if __name__ == '__main__':
    main()

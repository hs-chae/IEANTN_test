#!/usr/bin/env python3
"""Pin the actual generic and implicit reviewed-runtime bytes before trials."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import shutil
import subprocess
from common import need, pin, read, save, sha, tree


def implicit_tree(root, destination):
    """Describe existing backend mounts, including their original cross-root links.

    This does not create mounts or follow links. Literal symlinks are pinned as
    observed; all regular files in the existing directory are hashed.
    """
    root = Path(root)
    files = []
    for parent, directories, names in os.walk(root, followlinks=False):
        for name in sorted(directories + names):
            path = Path(parent) / name
            relative = path.relative_to(root).as_posix()
            if path.is_symlink():
                files.append({'path': relative, 'symlink': os.readlink(path)})
            elif path.is_file():
                files.append({'path': relative, 'bytes': path.stat().st_size,
                              'sha256': sha(path)})
            else:
                need(path.is_dir(), 'Nonregular implicit runtime input')
    save(destination, {'root': str(root), 'existing_backend_cross_root_links': True,
                       'files': sorted(files, key=lambda r: r['path'])})
    return pin(destination)


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--context', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    p.add_argument('--reuse-generic', type=Path)
    a = p.parse_args()
    need(not a.out.exists(), 'Fresh generic freeze required')
    a.out.mkdir()
    c = read(a.context)
    need(sha(c['compiler']) == c['compiler_sha256'], 'Changed compiler')
    compiler_root = Path(c['compiler']).parents[1]
    def generic_tree(origin, filename):
        if a.reuse_generic:
            prior = a.reuse_generic / filename
            need(read(prior)['root'] == str(origin), 'Reused generic root differs')
            shutil.copyfile(prior, a.out / filename)
            return pin(a.out / filename)
        return tree(origin, a.out / filename)

    mounts = [{'role': 'toolchain', 'source': str(compiler_root), 'target': '/opt/lean',
               'manifest': generic_tree(compiler_root, 'toolchain.json')}]
    paths = []
    libraries = c['generic_lean_path'].split(':')
    need(len(libraries) == len(c['generic_dependencies']), 'Generic library identity mismatch')
    for dep, lib in zip(c['generic_dependencies'], libraries, strict=True):
        name = dep['name']
        source = Path('/data/ivy-rh-propagation-20261120/generic-source') / name
        need(source.is_dir(), 'Missing sanitized generic source ' + name)
        for kind, origin in [('source', source), ('lib', Path(lib))]:
            target = '/generic/' + kind + '/' + name
            mounts.append({'role': 'generic', 'source': str(origin), 'target': target,
                           'revision': dep['revision'],
                           'manifest': generic_tree(origin, kind + '-' + name + '.json')})
            if kind == 'lib':
                paths.append(target)
    implicit = []
    for directory in ['/usr/lib/gcc', '/usr/include', '/usr/lib/x86_64-linux-gnu']:
        implicit.append({'source': directory,
                         'manifest': implicit_tree(Path(directory), a.out /
                            ('implicit-' + directory.replace('/', '_') + '.json'))})
    for name in ['mpmath', 'sympy']:
        origin = Path('/ryu/hyunsik/playground/independence/codex/ivy/'
                      'ieantn-deep-tertiary-exposure-a-20261117/coordinator/runner-generic-python') / name
        implicit.append({'source': str(origin),
                         'manifest': tree(origin, a.out / ('implicit-python-' + name + '.json'))})
    executables = []
    for name in ['gcc', 'g++', 'as', 'ld']:
        actual = shutil.which(name)
        need(actual is not None, 'Actual C tool unavailable: ' + name)
        actual = Path(actual).resolve()
        result = subprocess.run([str(actual), '--version'], capture_output=True, text=True)
        need(result.returncode == 0, 'C tool version failed: ' + name)
        executables.append({'name': name, **pin(actual), 'version': result.stdout.splitlines()[0]})
    save(a.out / 'RESULT.json', {'status': 'PASS_PINNED_ACTUAL_GENERIC_AND_C_TOOLCHAIN_NO_INFERENCE',
         'context': pin(a.context), 'mounts': mounts, 'lean_path': paths,
         'reviewed_backend_implicit_directories': implicit,
         'reviewed_backend_implicit_executables': executables,
         'implicit_boundary': 'Unchanged reviewed backend/base-spec mounts, same all conditions; '
            'no host filesystem expansion or new service access', 'model_calls': 0})
    print('PASS_GENERIC_TOOLCHAIN_NO_INFERENCE')


if __name__ == '__main__':
    main()

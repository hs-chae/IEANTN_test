#!/usr/bin/env python3
"""Fail-closed helpers for the preregistered matched mathematical study."""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(2**20), b''):
            digest.update(block)
    return digest.hexdigest()


def unique(items):
    result = {}
    for key, value in items:
        need(key not in result, 'Duplicate JSON key: ' + key)
        result[key] = value
    return result


def read(path):
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def save(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    need(not path.exists(), 'Fresh receipt required: ' + str(path))
    temporary = path.with_name('.' + path.name + '.tmp')
    with temporary.open('x') as stream:
        json.dump(value, stream, indent=2, allow_nan=False)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    try:
        os.link(temporary, path)
    finally:
        temporary.unlink()


def pin(path):
    path = Path(path)
    need(path.is_absolute() and path.is_file() and not path.is_symlink(),
         'Absolute regular file required: ' + str(path))
    return {'path': str(path), 'sha256': sha(path)}


def tree(root, destination):
    root = Path(root)
    need(root.is_absolute() and root.is_dir() and not root.is_symlink(), 'Regular tree required')
    rows = []
    for parent, directories, files in os.walk(root, followlinks=False):
        for name in sorted(directories + files):
            path = Path(parent) / name
            relative = path.relative_to(root).as_posix()
            if path.is_symlink():
                need(path.resolve().is_relative_to(root.resolve()), 'Symlink leaves assigned tree')
                rows.append({'path': relative, 'symlink': os.readlink(path)})
            elif path.is_file():
                rows.append({'path': relative, 'bytes': path.stat().st_size, 'sha256': sha(path)})
            else:
                need(path.is_dir(), 'Nonregular input in assigned tree')
    save(destination, {'root': str(root), 'files': sorted(rows, key=lambda row: row['path'])})
    return pin(destination)

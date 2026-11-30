#!/usr/bin/env python3
"""Compile the actual network core import closure with pinned generic dependencies.

Generated Challenges deliberately contain their original statement placeholders;
they are not accepted mathematical proof inputs. Application solutions are
verified by a separate pipeline which excludes those placeholders entirely.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as handle:
        for block in iter(lambda: handle.read(2**20), b''):
            digest.update(block)
    return digest.hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, 'Duplicate JSON key: '+key)
        result[key] = value
    return result


def strict_json(path):
    def invalid(value):
        raise ValueError('Nonfinite JSON value: '+value)
    return json.loads(path.read_text(), object_pairs_hook=unique_object, parse_constant=invalid)


def imports(text):
    # Core imports occur outside strings, before declarations. Strip nested Lean
    # block comments so citations and docstrings cannot create graph edges.
    clean = []
    depth = 0
    i = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == '\n':
                clean.append('\n')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            clean.append(text[i])
            i += 1
    require(depth == 0, 'Unterminated Lean comment')
    return [name for line in ''.join(clean).splitlines()
            if re.match(r'^\s*(?:public\s+)?import\s+', line)
            for name in re.sub(r'^\s*(?:public\s+)?import\s+', '', line).split()]


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    parser.add_argument('--workers', type=int, default=4)
    args = parser.parse_args()
    require(1 <= args.workers <= 4, 'Use between one and four workers')
    require(not args.out.exists(), 'Fresh output directory required')
    context = strict_json(args.context)
    compiler = Path(context['compiler'])
    require(sha(compiler) == context['compiler_sha256'], 'Pinned compiler changed')
    generic = [Path(path) for path in context['generic_lean_path'].split(':')]
    generic += [compiler.parent.parent/'lib/lean']
    sources = {'IEANTN': args.repository/'IEANTN.lean',
               'Tools.Hash': args.repository/'Tools/Hash.lean'}
    for source in (args.repository/'IEANTN').rglob('*.lean'):
        module = str(source.relative_to(args.repository).with_suffix('')).replace(os.sep, '.')
        require(module not in sources, 'Duplicate module identity')
        sources[module] = source
    selected = {}
    visiting = set()

    def visit(module):
        if module in selected:
            return
        if module not in sources:
            relative = module.replace('.', '/')+'.olean'
            require(any((root/relative).is_file() for root in generic),
                    'Missing generic import: '+module)
            return
        require(module not in visiting, 'Core import cycle: '+module)
        visiting.add(module)
        source = sources[module]
        deps = imports(source.read_text())
        for child in deps:
            visit(child)
        visiting.remove(module)
        selected[module] = {'module': module, 'source': str(source),
                            'source_sha256': sha(source), 'imports': deps}

    visit('IEANTN')
    visit('Tools.Hash')
    args.out.mkdir(parents=True)
    source_root = args.out/'source'
    objects = args.out/'objects'
    source_root.mkdir()
    objects.mkdir()
    for row in selected.values():
        copy = source_root/(row['module'].replace('.', '/')+'.lean')
        copy.parent.mkdir(parents=True, exist_ok=True)
        copy.write_bytes(Path(row['source']).read_bytes())
        require(sha(copy) == row['source_sha256'], 'Source copy changed')
    env = dict(os.environ, LEAN_PATH=str(objects)+':'+context['generic_lean_path'],
               PATH=str(compiler.parent)+os.pathsep+os.environ.get('PATH', ''))
    started = time.monotonic()

    def compile_one(module):
        row = selected[module]
        source = source_root/(module.replace('.', '/')+'.lean')
        obj = objects/(module.replace('.', '/')+'.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        tag = module.replace('.', '_')
        command = [str(compiler), '-j1', '-DautoImplicit=false',
                   '-DrelaxedAutoImplicit=false', '-DmaxSynthPendingDepth=3',
                   '--root='+str(source_root), '-o', str(obj), str(source)]
        start = time.monotonic()
        with (args.out/(tag+'.stdout')).open('xb') as out, (args.out/(tag+'.stderr')).open('xb') as err:
            result = subprocess.run(['/usr/bin/time', '-v', '-o', str(args.out/(tag+'.time')),
                                     *command], cwd=source_root, env=env, stdout=out, stderr=err)
        text = (args.out/(tag+'.stdout')).read_text()+(args.out/(tag+'.stderr')).read_text()
        require(result.returncode == 0 and obj.is_file(), 'Core compile failed: '+module)
        require(not re.search(r'PANIC|error(?:\([^)]*\))?:', text), 'Core diagnostic: '+module)
        require(sha(Path(row['source'])) == row['source_sha256'], 'Core source changed: '+module)
        rss = re.search(r'Maximum resident set size \(kbytes\):\s*(\d+)',
                        (args.out/(tag+'.time')).read_text())
        compiled = {**row, 'command': command, 'seconds': time.monotonic()-start,
                    'returncode': result.returncode, 'object_sha256': sha(obj),
                    'peak_RSS_KiB': int(rss[1]) if rss else None,
                    'stdout_sha256': sha(args.out/(tag+'.stdout')),
                    'stderr_sha256': sha(args.out/(tag+'.stderr')),
                    'is_statement_challenge': module.endswith('.Challenge')}
        (args.out/(tag+'.COMPILED.json')).write_text(json.dumps(compiled, indent=2)+'\n')
        return compiled

    pending = set(selected)
    done = set()
    running = {}
    rows = []
    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        while pending or running:
            ready = sorted(module for module in pending
                           if all(dep not in selected or dep in done
                                  for dep in selected[module]['imports']))
            for module in ready[:max(0, args.workers-len(running))]:
                pending.remove(module)
                running[pool.submit(compile_one, module)] = module
            require(bool(running), 'No topological core progress')
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for future in completed:
                module = running.pop(future)
                rows.append(future.result())
                done.add(module)
            if len(rows) % 40 == 0:
                print('CORE_COMPILED', len(rows), '/', len(selected), flush=True)
    require(len(rows) == len(selected), 'Incomplete core closure')
    receipt = {'status': 'PASS_SOURCE_COLD_COMPLETE_CORE_CLOSURE_INTENDED_CHALLENGE_PLACEHOLDERS',
               'rows': rows, 'seconds': time.monotonic()-started,
               'compiler_seconds_sum': sum(row['seconds'] for row in rows),
               'peak_individual_RSS_KiB': max(row['peak_RSS_KiB'] for row in rows),
               'context_sha256': sha(args.context), 'compiler_sha256': context['compiler_sha256'],
               'driver_sha256': sha(Path(__file__)), 'workers': args.workers,
               'old_application_objects_used': False,
               'challenge_placeholders_are_proof_inputs': False}
    temporary = args.out/'RESULT.tmp'
    temporary.write_text(json.dumps(receipt, indent=2)+'\n')
    temporary.replace(args.out/'RESULT.json')
    print(receipt['status'], len(rows), flush=True)


if __name__ == '__main__':
    main()

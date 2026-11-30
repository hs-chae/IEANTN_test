#!/usr/bin/env python3
"""Rebuild actual C outputs and the complete fresh source-first endpoint-log closure.
Generic pinned library objects may be reused; application objects are always fresh.
"""
import argparse, ctypes, hashlib, json, os, re, shutil, subprocess, sys, time
from pathlib import Path


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    digest = hashlib.sha256()
    with path.open('rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            digest.update(block)
    return digest.hexdigest()


def atomic_json(path, value):
    temporary = path.with_suffix(path.suffix + '.tmp')
    with temporary.open('x') as stream:
        json.dump(value, stream, indent=2)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(temporary, path)


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--workspace', type=Path, required=True)
    parser.add_argument('--cc', default='cc')
    parser.add_argument('--module', action='append')
    args = parser.parse_args()
    repo = args.repository.resolve()
    work = args.workspace.resolve()
    need(not work.exists(), 'fresh reproduction directory required')
    context = json.loads(args.context.read_text())
    compiler = Path(context['compiler'])
    need(sha(compiler) == context['compiler_sha256'], 'pinned Lean compiler changed')
    cc = shutil.which(args.cc)
    need(cc is not None, 'C compiler unavailable')
    cc = Path(cc).resolve()
    base = repo / 'Solutions/ButheRepair.v1/pv/logs'
    source = base / 'endpoint_log_lower.c'
    old = repo / 'Solutions/ButheRepair.v1/pv/buthe_theta_cells.c'
    raw = source.read_bytes()
    original = old.read_bytes()
    begin = original.index(b'uint64_t anchor_atanh_lower')
    end = original.index(b'uint64_t psi_prime_power_base')
    need(raw.count(original[begin:end]) == 1, 'original helper bytes were altered')
    encoded = bytes(int(v) for v in re.findall(r'Char.ofNat ([0-9]+)',
                    (base / 'lean/ButheLogSource.lean').read_text()))
    need(encoded == raw, 'formal embedded source differs from actual C bytes')
    work.mkdir(parents=True)
    objects = work / 'objects'
    logs = work / 'logs'
    objects.mkdir()
    logs.mkdir()
    started = time.monotonic()
    commands = []

    def run(label, command):
        out = logs / (label + '.stdout')
        err = logs / (label + '.stderr')
        with out.open('xb') as stdout, err.open('xb') as stderr:
            result = subprocess.run(command, stdout=stdout, stderr=stderr, cwd=repo,
                                    timeout=1800)
        need(result.returncode == 0, 'command failed: ' + label)
        commands.append({'label': label, 'command': list(map(str, command)),
                         'returncode': result.returncode, 'stdout_sha256': sha(out),
                         'stderr_sha256': sha(err)})
        return out.read_bytes()

    run('cc-version', [str(cc), '--version'])
    executable = work / 'endpoint-log'
    library = work / 'endpoint-log.so'
    run('compile-c', [str(cc), '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                      str(source), '-o', str(executable)])
    run('compile-shared-c', [str(cc), '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror',
                             '-shared', '-fPIC', str(source), '-o', str(library)])
    need(ctypes.sizeof(ctypes.c_uint64) == 8 and
         ctypes.sizeof(ctypes.c_ulonglong) >= 8, 'documented uint64/printf ABI not applicable')
    module = ctypes.CDLL(str(library))
    function = module.endpoint_log_lower
    function.argtypes = [ctypes.c_uint64]
    function.restype = ctypes.c_uint64
    maximum = 2**64 - 1
    valid = [2, 3, 4, 8191, 8192, 16383, 16384, 65535, 65536, 9999999, 10000000]
    returned = [{'n': n, 'word': int(function(n))} for n in valid]
    invalid = [{'n': n, 'word': int(function(n))} for n in [0, 1, 10000001, maximum]]
    need(all(row['word'] == maximum for row in invalid), 'invalid input was not rejected')
    printed = run('execute-c', [str(executable)])
    need(printed == (str(returned[-1]['word']) + '\n').encode(),
         'successful status alone is insufficient: stdout differs from actual function result')
    atomic_json(work / 'C_EXECUTION.json', {
        'status': 'ACTUAL_COMPILED_C_EXECUTION_NOT_LEAN_ACCEPTANCE_YET',
        'source_sha256': sha(source), 'original_source_sha256': sha(old),
        'cc': str(cc), 'cc_sha256': sha(cc), 'executable_sha256': sha(executable),
        'library_sha256': sha(library), 'actual_function_outputs': returned,
        'invalid_input_outputs': invalid, 'stdout_bytes': printed.decode('ascii'),
        'trust': 'Ordinary compiler/runtime/OS, ctypes ABI, printf and hardware contracts.'})
    generated = work / 'ButheLogExamples.lean'
    lines = ['import ButheLogSourceAPI', 'set_option maxHeartbeats 0',
             'namespace ButheRepair.LogPV.Examples',
             'open ButheRepair.LogPV.SourceAPI RHFrontier.FinitePsiPV.Model']
    for row in returned:
        n, word = row['n'], row['word']
        lines.extend([f'theorem example_{n} : SourceLogWord {n} {word} :=',
                      f'  source_log_word_of_eq {n} {word} (by decide) (by decide)',
                      '    (by decide +kernel)', f'#print axioms example_{n}'])
    lines.append('end ButheRepair.LogPV.Examples')
    generated.write_text('\n'.join(lines) + '\n')
    flat = {p.stem: p for p in (base / 'lean').glob('*.lean')}
    flat['ButheLogExamples'] = generated
    flat.update({
        'FinitePsiModel': repo / 'Solutions/RHFrontier.v1/pv/lean/FinitePsiModel.lean',
        'FinitePsiArithmetic': repo / 'Solutions/RHFrontier.v1/pv/lean/FinitePsiArithmetic.lean',
        'FiniteLogBounds': repo / 'Solutions/RHFrontier.v1/integration/FiniteLogBounds.lean',
        'ScalarHost': repo / 'Solutions/RH080Next.v1/pv/lean/ScalarHost.lean'})
    roots = args.module or ['ButheLogTrustAudit', 'ButheLogExamples']
    state, plan = {}, []
    generic = ('Mathlib', 'Lean', 'Std', 'Init', 'Aesop', 'Qq', 'Batteries',
               'Plausible', 'ProofWidgets')

    def visit(name):
        if name.startswith(generic):
            return
        if state.get(name) == 2:
            return
        need(state.get(name) != 1, 'import cycle')
        state[name] = 1
        path = (repo / 'Solutions/RH080Study.v1/pv/lean' /
                (name.replace('.', '/') + '.lean')) if name.startswith('GoldbachDirect.') else flat.get(name)
        need(path is not None and path.is_file(), 'unmapped module ' + name)
        imports = []
        for line in path.read_text().splitlines():
            match = re.fullmatch(r'import\s+([A-Za-z0-9_. ]+)\s*', line)
            if match:
                imports.extend(match[1].split())
        for child in imports:
            visit(child)
        plan.append({'module': name, 'source': str(path), 'source_sha256': sha(path)})
        state[name] = 2

    for root in roots:
        visit(root)
    need(all(state.get(root) == 2 for root in roots) and plan, 'all roots must be rebuilt')
    atomic_json(work / 'PLAN.json', {'roots': roots, 'sources': plan,
                 'context_sha256': sha(args.context), 'runner_sha256': sha(Path(__file__)),
                 'inherited_application_objects': False})
    environment = dict(os.environ, LEAN_PATH=str(objects) + ':' + context['generic_lean_path'])
    rows = []
    for item in plan:
        name, path = item['module'], Path(item['source'])
        need(sha(path) == item['source_sha256'], 'source changed before compilation')
        obj = objects / (name.replace('.', '/') + '.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        prefix = logs / name
        root_path = repo / 'Solutions/RH080Study.v1/pv/lean' if name.startswith('GoldbachDirect.') else path.parent
        command = ['/usr/bin/time', '-v', '-o', str(prefix) + '.time', str(compiler),
                   '-j1', '--root=' + str(root_path), '-o', str(obj), str(path)]
        tick = time.monotonic()
        with Path(str(prefix) + '.stdout').open('xb') as out, Path(str(prefix) + '.stderr').open('xb') as err:
            result = subprocess.run(command, stdout=out, stderr=err, env=environment, cwd=repo,
                                    timeout=1800)
        text = Path(str(prefix) + '.stdout').read_text() + Path(str(prefix) + '.stderr').read_text()
        need(result.returncode == 0 and obj.is_file(), 'Lean compilation failed: ' + name)
        need(not re.search(r'PANIC|error(?:\([^)]*\))?:|sorryAx|declaration uses [\'`]sorry', text),
             'Lean diagnostic rejected: ' + name)
        for axs in re.findall(r'depends on axioms:\s*\[([^\]]*)\]', text, re.S):
            need({v.strip() for v in axs.split(',') if v.strip()} <=
                 {'propext', 'Classical.choice', 'Quot.sound'}, 'nonstandard axiom: ' + name)
        need(sha(path) == item['source_sha256'], 'source changed during compilation')
        rss = re.search(r'Maximum resident set size \(kbytes\):\s*([0-9]+)',
                        Path(str(prefix) + '.time').read_text())
        rows.append({**item, 'command': command, 'returncode': result.returncode,
                     'seconds': time.monotonic() - tick, 'object_sha256': sha(obj),
                     'peak_RSS_KiB': int(rss[1]) if rss else None})
        atomic_json(work / 'PROGRESS.json', {'completed': len(rows), 'total': len(plan), 'rows': rows})
    atomic_json(work / 'RESULT.json', {
        'status': 'PASS_FRESH_SOURCE_LOG_PROGRAM_EXECUTION_MATH_AND_EXAMPLE_CLOSURE',
        'seconds': time.monotonic() - started, 'rows': rows, 'execution_commands': commands,
        'source_sha256': sha(source), 'c_execution_receipt_sha256': sha(work / 'C_EXECUTION.json'),
        'compiler_sha256': sha(compiler), 'context_sha256': sha(args.context),
        'runner_sha256': sha(Path(__file__)), 'inherited_application_objects': False,
        'boundary': 'Verified scalar-C syntax/model execution/math; ordinary compiler/runtime/OS/API/hardware trusted.'})
    print('PASS_FRESH_SOURCE_LOG_PROGRAM_EXECUTION_MATH_AND_EXAMPLE_CLOSURE', flush=True)


if __name__ == '__main__':
    main()

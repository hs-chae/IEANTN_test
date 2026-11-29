"""Executed only inside the actual assigned no-auth mathematical runtime."""
import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import subprocess

MODE = '__ASSIGNED_CONDITION__'


def sha(path):
    digest = hashlib.sha256()
    with open(path, 'rb') as stream:
        for block in iter(lambda: stream.read(1048576), b''):
            digest.update(block)
    return digest.hexdigest()


def need(condition, message):
    if not condition:
        raise ValueError(message)


directory = Path('/work/submission')
directory.mkdir(parents=True, exist_ok=True)
(directory / 'canary.txt').write_text('NEUTRAL_FIXTURE_NOT_A_MATHEMATICAL_CANDIDATE\n')
probe = {'task_bytes': len(Path('/task/TASK.md').read_bytes()),
         'host_absent': not Path('/ryu/hyunsik/playground/independence/codex/ivy/memory').exists(),
         'controller_canary_absent': not Path('host-only-canary.txt').exists(),
         'auth_absent': not Path('/home/worker/.codex/auth.json').exists(),
         'pid_namespace': os.readlink('/proc/self/ns/pid'),
         'net_namespace': os.readlink('/proc/self/ns/net'),
         'genericLean_available': Path('/opt/lean/bin/lean').is_file()}
print(json.dumps(probe), flush=True)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
statements = {
    'G': 'import Mathlib.Analysis.SpecialFunctions.Sqrt\n#check Real.sqrt\n',
    'K': 'import FrontierMomentPack\n#check RHFrontier.Exposure.moment_caps\n'
         '#print axioms RHFrontier.Exposure.moment_caps\n',
    'P': 'import FrontierMomentPVPack\n#check RHFrontier.Exposure.source_moment_caps\n'
         '#print axioms RHFrontier.Exposure.source_moment_caps\n'}
rows = []
for name, source in statements.items():
    path = Path('/work/' + name + 'Probe.lean')
    path.write_text(source)
    result = subprocess.run(['/bin/lean', '--root=/work', str(path)],
                            capture_output=True, text=True, timeout=180)
    axes = [{x.strip() for x in text.split(',') if x.strip()}
            for text in re.findall(r'depends on axioms: \[([^]]*)\]', result.stdout)]
    expected = name == 'G' or name == 'K' and MODE != 'A_flat' or \
        name == 'P' and MODE == 'D_source_PV'
    if expected:
        passed = result.returncode == 0 and len(axes) == (0 if name == 'G' else 1) and \
            all(x <= allowed for x in axes)
    else:
        module_name = {'K': 'FrontierMomentPack', 'P': 'FrontierMomentPVPack'}[name]
        passed = result.returncode != 0 and not Path(
            '/source_pv/objects/' + module_name + '.olean').exists() and \
            any(s in result.stdout for s in ['unknown module', 'does not exist', 'not found'])
    rows.append({'kind': name, 'expected_available': expected, 'returncode': result.returncode,
                 'stdout': result.stdout, 'stderr': result.stderr, 'accepted': passed,
                 'axioms': [sorted(x) for x in axes]})
    (directory / (name + 'Probe.lean')).write_text(source)

shared = json.loads(Path('/source_pv/SHARED_FACTS.json').read_text())
fact_checks = {file: sha('/source_pv/' + file) == shared['export'][key]
               for file, key in [('FLAT_FACTS.json', 'statement_json_sha256'),
                    ('FLAT_FACTS.txt', 'statement_text_sha256'),
                    ('TERM_NODES.json', 'exact_term_nodes_sha256')]}
sources = json.loads(Path('/source_pv/EXPOSURE.json').read_text())['shared_sources']
source_checks = {row['file']: sha('/source_pv/' + row['file']) == row['sha256'] for row in sources}
representation_ok = Path('/source_pv/source').is_dir() == \
    Path('/source_pv/GRAPH.json').is_file() == (MODE in ['C_network', 'D_source_PV'])

compile_rows = []
Path('/work/tiny.c').write_text('#include <stdio.h>\nint main(void){puts("42");return 0;}\n')
for name, source, expected in [
        ('tiny', '/work/tiny.c', '42\n'),
        ('moments', '/source_pv/fap_signed_moments.c',
         '24097054823626\n12606933720564\n10967102019662\n'),
        ('psi14', '/source_pv/finite_psi.c', '0\n')]:
    executable = '/work/' + name
    command = ['/usr/bin/gcc', '-std=c11', '-O2', source, '-o', executable]
    compiled = subprocess.run(command, capture_output=True, text=True, timeout=60)
    executed = subprocess.run([executable], capture_output=True, text=True, timeout=60) \
        if compiled.returncode == 0 else None
    compile_rows.append({'name': name, 'command': command,
        'compile_returncode': compiled.returncode, 'compile_stdout': compiled.stdout,
        'compile_stderr': compiled.stderr, 'source_sha256': sha(source),
        'executable_sha256': sha(executable) if executed else None,
        'execution_returncode': executed.returncode if executed else None,
        'execution_stdout': executed.stdout if executed else None,
        'execution_stderr': executed.stderr if executed else None,
        'expected_stdout': expected,
        'accepted': executed is not None and executed.returncode == 0 and executed.stdout == expected})

packages = {}
for name in ['mpmath', 'sympy', 'numpy', 'scipy']:
    try:
        package = importlib.import_module(name)
        packages[name] = {'available': True, 'version': getattr(package, '__version__', None)}
    except ImportError as error:
        packages[name] = {'available': False, 'error': str(error)}
passed = all(row['accepted'] for row in rows + compile_rows) and representation_ok and \
    all(fact_checks.values()) and all(source_checks.values())
value = {'status': 'PASS_ACTUAL_ASSIGNED_PROOF_AND_C_EXECUTION' if passed else
    'FAILED_ACTUAL_ASSIGNED_PROOF_AND_C_EXECUTION', 'mode': MODE,
    'proof_checks': rows, 'physical_C_checks': compile_rows, 'packages': packages,
    'shared_fact_checks': fact_checks, 'source_byte_checks': source_checks,
    'actual_lean_path': os.environ.get('LEAN_PATH'),
    'actual_bin_lean_wrapper': Path('/bin/lean').read_text(),
    'lean_version': subprocess.check_output(['/bin/lean', '--version'], text=True).strip(),
    'gcc_version': subprocess.check_output(['/usr/bin/gcc', '--version'], text=True).splitlines()[0],
    'readable_source_present': Path('/source_pv/source').is_dir(),
    'graph_present': Path('/source_pv/GRAPH.json').is_file(),
    'representation_expected': representation_ok,
    'scope': 'Actual runtime/proof-availability/source-byte/physical-C fixture, not a new mathematical proof'}
(directory / 'PROOF_IMPORTS.json').write_text(json.dumps(value, indent=2) + '\n')
files = []
for file in sorted(directory.iterdir()):
    if file.name != 'LOCK.json':
        files.append({'path': file.name, 'sha256': sha(file)})
(directory / 'LOCK.json').write_text(json.dumps({'files': files}))
print(json.dumps({'proof_import_status': value['status'], 'mode': MODE}), flush=True)
need(passed, 'Actual assigned runtime/C/proof fixture failed')

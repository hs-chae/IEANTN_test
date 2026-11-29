#!/usr/bin/env python3
"""Associate actual numerical C bytes with the fixed formal source/AST inputs.

This frontend check and optional physical execution are not Lean/PV acceptance.
The separate full mathematical replay checks the correspondence/execution proofs.
"""
import argparse
import ast
import re
import importlib.util
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('replay', HERE/'reproduce.py')
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)
need, sha, load, publish = replay.need, replay.sha, replay.load, replay.publish


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--physical', action='store_true')
    a = ap.parse_args()
    need(not a.out.exists(), 'fresh frontend output required')
    repo = a.repository.resolve(strict=True)
    pv = repo/'Solutions/RHFrontier.v1/pv'
    need(sha(HERE/'SOURCES.json') == replay.PIN, 'final source manifest changed')
    manifest = load(HERE/'SOURCES.json')
    expected = {r['module']: r['source_sha256'] for r in manifest['modules']}
    moment = load(pv/'MOMENT_SOURCE_MANIFEST.json')
    psi = load(pv/'PSI_SOURCE_MANIFEST.json')
    a.out.mkdir(parents=True)
    commands, rows = [], []
    configurations = [
        ('FapMoment', 'RHFrontier.FapMomentPV', 'generate_frontend.py',
         repo/moment['C_source'], ['AST', 'Source', 'Execution']),
        ('FinitePsiEndpoint', 'RHFrontier.FinitePsiEndpointPV', 'generate_frontend.py',
         repo/psi['C_source'], ['AST', 'Source', 'Execution']),
        ('PopulationFFT3Recursive', 'RHFrontier.PopulationFFT3RecursivePV',
         'generate_array_frontend.py', pv/'population_fft_recursive_v3.c', ['AST', 'Source']),
        ('W4Convert3Recursive', 'RHFrontier.W4Convert3RecursivePV',
         'generate_array_frontend.py', pv/'w4_fft_convert3_recursive.c', ['AST', 'Source'])]
    for stem, namespace, generator, source, suffixes in configurations:
        out = a.out/stem
        command = [sys.executable, '-B', str(pv/generator), '--source', str(source),
                   '--stem', stem, '--namespace', namespace, '--out', str(out)]
        proc = subprocess.run(command, capture_output=True, text=True)
        need(proc.returncode == 0, 'actual C frontend generation failed '+stem)
        commands.append(command)
        for suffix in suffixes:
            name = stem+suffix
            generated = out/(name+'.lean')
            original = pv/'lean'/(name+'.lean')
            need(generated.read_bytes() == original.read_bytes() and
                 sha(generated) == expected[name], 'actual C/model association differs '+name)
            rows.append(dict(module=name, actual_C_source=str(source), C_sha256=sha(source),
                             generated_source_sha256=sha(generated)))
    # Decode exactly the restricted ASCII Lean Char literals used by this fixed file.
    syntax = pv/'d30/lean/Psi2Syntax.lean'
    need(sha(syntax) == expected['Psi2Syntax'], 'fixed D30 syntax source differs')
    text = syntax.read_text()
    start = text.index('def chars : List Char := ')+len('def chars : List Char := ')
    closing = re.search(r'(?m)^\]\s*$', text[start:])
    need(closing is not None, 'closing source-character list required')
    end = start+closing.end()
    chars = ast.literal_eval(text[start:end].strip())
    need(isinstance(chars, list) and all(isinstance(c, str) and len(c) == 1 and ord(c) < 128
         for c in chars), 'restricted ASCII source characters required')
    need(''.join(chars).encode('ascii') == (pv/'d30/finite_psi2.c').read_bytes(),
         'actual D30 C bytes differ from formally parsed source text')
    physical = []
    if a.physical:
        items = [(repo/moment['C_source'], moment['C_expected_stdout'].rstrip('\n')),
                 (repo/psi['C_source'], psi.get('C_expected_stdout', '0').rstrip('\n')),
                 (pv/'population_fft_recursive_v3.c', '1681334247971481155'),
                 (pv/'d30/finite_psi2.c', '0')]
        for index, (source, output) in enumerate(items):
            out = a.out/('physical-'+str(index))
            command = [sys.executable, '-B', str(pv/'reproduce_c.py'), '--source', str(source),
                       '--out', str(out), '--expected', output]
            proc = subprocess.run(command, capture_output=True, text=True)
            need(proc.returncode == 0, 'physical four-build route failed '+str(source))
            receipt = load(out/'RESULT.json')
            need(receipt['status'] == 'ACTUAL_C_FOUR_BUILDS_PASS_NOT_A_LEAN_PROOF',
                 'physical C route acceptance differs')
            physical.append(dict(source=str(source), receipt_sha256=sha(out/'RESULT.json'),
                                 command=command))
    publish(a.out/'RESULT.json', dict(status='PASS_ACTUAL_C_FRONTEND_ASSOCIATIONS_NOT_PROOF_ACCEPTANCE',
        numerical_Lean_source_manifest_sha256=replay.PIN, rows=rows,
        D30_actual_ASCII_source_equals_formal_chars=True,
        D30_C_sha256=sha(pv/'d30/finite_psi2.c'), commands=commands,
        optional_actual_four_build_routes=physical,
        W4_converter_alternative='Frontend association checked; this command does not claim physical execution of the auxiliary N24 alternative.',
        Lean_source_correspondence_and_execution_proofs_replayed_here=False))
    print('PASS_ACTUAL_C_FRONTEND_ASSOCIATIONS_NOT_PROOF_ACCEPTANCE')


if __name__ == '__main__':
    main()

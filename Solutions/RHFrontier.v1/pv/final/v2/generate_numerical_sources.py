#!/usr/bin/env python3
"""Regenerate fixed numerical source/CSV groups; never proof/PV acceptance."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('replay', HERE/'reproduce.py')
replay = importlib.util.module_from_spec(spec)
spec.loader.exec_module(replay)
need, sha, load, publish = replay.need, replay.sha, replay.load, replay.publish


def main():
    ap = argparse.ArgumentParser(allow_abbrev=False)
    ap.add_argument('--repository', type=Path, required=True)
    ap.add_argument('--out', type=Path, required=True)
    ap.add_argument('--preflight-only', action='store_true')
    a = ap.parse_args()
    need(not a.out.exists(), 'fresh generation output required')
    repo = a.repository.resolve(strict=True)
    need(sha(HERE/'SOURCES.json') == replay.PIN, 'fixed release manifest changed')
    manifest = load(HERE/'SOURCES.json')
    scripts = load(HERE/'GENERATOR_SOURCES.json')
    for row in scripts['files']:
        path = replay.relative(repo, row['path'])
        need(sha(path) == row['sha256'], 'generator/input differs '+row['path'])
    a.out.mkdir(parents=True)
    if a.preflight_only:
        publish(a.out/'RESULT.json', dict(status='GENERATOR_INPUT_PREFLIGHT_NO_DATA_OR_PROOF',
            source_files=len(scripts['files']), numerical_source_manifest_sha256=replay.PIN))
        print('GENERATOR_INPUT_PREFLIGHT_NO_DATA_OR_PROOF')
        return
    parts = Path('/proc/self/cgroup').read_text().strip().split(':', 2)
    need(len(parts) == 3 and parts[0] == '0', 'owned cgroupv2 required')
    cg = Path('/sys/fs/cgroup')/parts[2].lstrip('/')
    maximum = (cg/'memory.max').read_text().strip()
    need(maximum != 'max' and 64*2**30 <= int(maximum) <= 300*2**30 and
         (cg/'memory.swap.max').read_text().strip() == '0',
         'bounded owned64..300GiB/noSwap cgroup required')
    groups = a.out/'groups'
    groups.mkdir()
    pv = repo/'Solutions/RHFrontier.v1/pv'
    old = repo/'Solutions/RH080Next.v1'
    input_dir = a.out/'population-input'
    commands = [
        [sys.executable, '-B', str(pv/'generate_population_v3.py'), '--out', str(input_dir)],
        [sys.executable, '-B', str(pv/'produce_population_fft.py'), '--stages', '17',
         '--witness', str(input_dir/'witness.json'), '--out', str(groups/'population17')],
        [sys.executable, '-B', str(old/'dual/produce_fft_forest_certificate.py'),
         '--stages', '17', '--out', str(groups/'old-fap17')],
        [sys.executable, '-B', str(repo/'Solutions/RHFrontier.v1/pnt/regenerate_w4_source_data.py'),
         '--repository', str(repo), '--out', str(groups/'old-w4-24')]]
    started = time.monotonic()
    executed = []
    for index, command in enumerate(commands):
        stdout = a.out/('generator'+str(index)+'.stdout')
        stderr = a.out/('generator'+str(index)+'.stderr')
        timing = a.out/('generator'+str(index)+'.time')
        stamp = time.monotonic()
        with stdout.open('wb') as out, stderr.open('wb') as err:
            proc = subprocess.run(['/usr/bin/time', '-v', '-o', str(timing), *command],
                                  cwd=repo, stdout=out, stderr=err)
        need(proc.returncode == 0, 'generator failed; preserved logs '+str(index))
        executed.append(dict(command=command, returncode=proc.returncode,
            seconds=time.monotonic()-stamp, stdout_sha256=sha(stdout),
            stderr_sha256=sha(stderr), time_sha256=sha(timing)))
    need(sha(input_dir/'population_fft_recursive_v3.c') == sha(pv/'population_fft_recursive_v3.c'),
         'actual C input instantiation differs')
    checked = []
    for row in manifest['modules']:
        if 'population_generated_source' not in row:
            continue
        path = replay.relative(groups, row['population_generated_source'])
        need(sha(path) == row['source_sha256'], 'numerical source differs '+row['module'])
        checked.append(dict(module=row['module'], relative_source=row['population_generated_source'],
                            sha256=row['source_sha256']))
    need(len(checked) == 1096, 'exact1096 regenerated numerical Lean files required')
    for row in manifest['sidecars']:
        path = replay.relative(groups, str(Path(row['group'])/row['file']))
        need(sha(path) == row['sha256'], 'numerical CSV differs '+str(path))
    need(len(manifest['sidecars']) == 1005, 'exact1005 numerical CSV files required')
    publish(a.out/'RESULT.json', dict(status='PASS_REGENERATED1096_SOURCES_1005_CSV_NO_PROOF_ACCEPTANCE',
        seconds=time.monotonic()-started, numerical_source_manifest_sha256=replay.PIN,
        generator_source_manifest_sha256=sha(HERE/'GENERATOR_SOURCES.json'), commands=executed,
        numerical_sources=checked, numerical_sidecars=manifest['sidecars'],
        actual_C_instantiation_unchanged=True, application_proof_objects_produced=False,
        original_algorithm_inputs_parameters_unchanged=True, random_seed=None))
    print('PASS_REGENERATED1096_SOURCES_1005_CSV_NO_PROOF_ACCEPTANCE')


if __name__ == '__main__':
    main()

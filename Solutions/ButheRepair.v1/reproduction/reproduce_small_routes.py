#!/usr/bin/python3
"""Replay portable data/frontend/C and fresh LOG routes, without the large bank.

This checks bundle portability and reproduction only. It does not replace the
complete source-cold application build or its final dependency audit.
"""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import time


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--context', type=Path, required=True)
    parser.add_argument('--workspace', type=Path, required=True)
    parser.add_argument('--manifest', type=Path)
    parser.add_argument('--without-log-build', action='store_true')
    args = parser.parse_args()
    repo = args.repository.resolve(strict=True)
    work = args.workspace.resolve()
    base = repo / 'Solutions/ButheRepair.v1'
    manifest = args.manifest or base / 'reproduction/APPLICATION_SOURCE_MAP_FINAL_v1.json'
    driver = base / 'reproduction/reproduce_all_v2.py'
    spec = importlib.util.spec_from_file_location('portable_source_cold_master', driver)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    module.need(not work.exists(), 'Fresh small-route workspace required')
    module.need(work != repo and not work.is_relative_to(repo),
                'Small-route output must be outside the repository')
    context = module.load(args.context)
    compiler, rows = module.validate(repo, context, module.load(manifest))
    work.mkdir(parents=True)
    start = time.monotonic()
    regenerated = module.regenerate(repo, work / 'regeneration', rows)
    regeneration_hash = module.validate_regeneration(repo, work, rows)
    log_hash = None
    if not args.without_log_build:
        module.command([
            '/usr/bin/python3', base / 'pv/logs/reproduce_logs.py',
            '--repository', repo, '--context', args.context,
            '--workspace', work / 'physical-logs'
        ], work, 'physical-log-reproduction')
        log_hash = module.validate_log_stage(repo, work / 'physical-logs')
    module.atomic(work / 'RESULT.json', {
        'status': 'PASS_PORTABLE_SMALL_REPRODUCTION_ROUTES_NOT_FULL_APPLICATION_BUILD',
        'seconds': time.monotonic() - start,
        'repository': str(repo),
        'runner_sha256': module.sha(Path(__file__)),
        'master_runner_sha256': module.sha(driver),
        'manifest_sha256': module.sha(manifest),
        'context_sha256': module.sha(args.context),
        'compiler_sha256': module.sha(compiler),
        'mapped_application_sources': len(rows),
        'regenerated_Lean_sources': len(regenerated['regenerated_Lean_sources']),
        'regeneration_receipt_sha256': regeneration_hash,
        'fresh_log_receipt_sha256': log_hash,
        'full_application_bank_recompiled': False,
        'inherited_application_objects': False,
        'python_optimization': __import__('sys').flags.optimize,
        'disk_bytes': module.disk_bytes(work)
    })
    print('PASS_PORTABLE_SMALL_ROUTES_NO_FULL_BANK_REPLAY', flush=True)


if __name__ == '__main__':
    main()

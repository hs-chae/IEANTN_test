#!/usr/bin/python3
"""Record exact source inputs of the public master and portable small routes.

The explicit dynamic-route census is intentionally separate from Lean imports.
No old proof object or private machine-specific generic context is an input.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(path):
    need(path.is_file() and not path.is_symlink(), 'Missing/aliased input ' + str(path))
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(allow_abbrev=False)
    parser.add_argument('--repository', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    repo = args.repository.resolve(strict=True)
    relative = 'Solutions/ButheRepair.v1/'
    base = repo / relative
    manifest_path = base / 'reproduction/APPLICATION_SOURCE_MAP_FINAL_v1.json'
    manifest = json.loads(manifest_path.read_text())
    rows = {}

    def add(path, role, route):
        path = Path(path)
        source = repo / path
        digest = sha(source)
        key = str(path)
        if key not in rows:
            rows[key] = {'file': key, 'sha256': digest, 'roles': [], 'routes': []}
        row = rows[key]
        need(row['sha256'] == digest, 'Source changed during inventory')
        if role not in row['roles']:
            row['roles'].append(role)
        if route not in row['routes']:
            row['routes'].append(route)

    for row in manifest['sources']:
        add(row['file'], row.get('role', 'proof-application'), 'source-cold-Lean-build')
    for row in manifest['compile_time_source_assets']:
        add(row['file'], 'compile-time-source-asset', 'Lean-include_str')
    for item in [
        'reproduction/reproduce_all_v2.py',
        'reproduction/reproduce_small_routes.py',
        'reproduction/reproduce_grid_data.py',
        'reproduction/generate_theta_grid.py',
        'reproduction/generate_fan_finite_inputs.py',
        'reproduction/make_generic_context.py',
        'reproduction/prepare_runtime_inventory.py',
        'pv/generate_theta_trace.py', 'pv/generate_theta_post.py',
        'pv/generate_theta_signed.py', 'analytic/generate_packed_grid.py',
        'pv/moments/replay_grid.py', 'pv/logs/reproduce_logs.py'
    ]:
        add(relative + item, 'executable-Python-source', 'master-dynamic-child-routes')
    for item in [
        'pv/buthe_theta_cells.c', 'pv/moments/prime_block_moment.c',
        'pv/logs/endpoint_log_lower.c', 'pv/moments/replay_grid.c',
        'numerical/discover_theta_grid.c', 'numerical/prime_blocks.csv',
        'consumers/generated/SOURCE_MANIFEST.json',
        'reproduction/APPLICATION_SOURCE_MAP_FINAL_v1.json'
    ]:
        add(relative + item, 'source-or-frozen-generator-input', 'numerical-regeneration-and-physical-replay')
    for path in (base / 'consumers/generated').glob('*.lean'):
        add(path.relative_to(repo), 'fixed-proof-text-generator-template', 'Fan42-regeneration')
    # reproduce_logs.py enumerates the complete LOG source directory, not only
    # its current static transitive import closure.
    for path in (base / 'pv/logs/lean').glob('*.lean'):
        add(path.relative_to(repo), 'LOG-flat-source-map-input', 'fresh-LOG-subbuild')
    external = [
        ('Solutions/RHFrontier.v1/pv/generate_frontend.py',
         'executable-Python-source', 'three-source-frontends'),
        ('Solutions/RH080Study.v1/pv/parse_source.py',
         'dynamically-imported-Parser-source', 'three-source-frontends'),
        ('Solutions/RH080Next.v1/pv/lean/WindowExecution.lean',
         'scalar-interpreter-text-template', 'three-source-frontends'),
        ('Solutions/RHFrontier.v1/reproduction/prepare_bounded_run.py',
         'resource-launcher-source', 'optional-Linux-resource-guard'),
        ('Solutions/RH080Next.v1/reproduction/bootstrap_quiescent_resource_guard_v4.py',
         'resource-guard-template', 'optional-Linux-resource-guard'),
        ('Solutions/RH080Next.v1/pv/supervise_resource_run.py',
         'dynamically-imported-resource-helper', 'optional-Linux-resource-guard')
    ]
    for path, role, route in external:
        add(path, role, route)
    payload = {
        'schema': 'ieantn-master-runtime-source-inventory-v1',
        'status': 'EXACT_RUNTIME_INPUT_CENSUS_NOT_MATHEMATICAL_ACCEPTANCE',
        'master': relative + 'reproduction/reproduce_all_v2.py',
        'application_manifest_sha256': sha(manifest_path),
        'files': [rows[key] for key in sorted(rows)],
        'external_nonapplication_helpers': [item[0] for item in external],
        'platform_dependencies': ['Linux Python>=3.10 with pidfd for guard',
            'GCC/cc, GNU time, git, prlimit; systemd-user and taskset for optional guard',
            'pinned Lean4.34.0-rc2 and exact8 generic revisions in make_generic_context.py'],
        'locally_generated_not_bundled': [
            'generic-context.json: generated locally with make_generic_context.py',
            'all new numerical outputs, compiler objects and execution receipts'],
        'excluded_inactive_routes': [
            'parse_source.py standalone main/dual_grid.c: imported only for Parser; main is not called',
            'WindowAST.lean: only its template import text is replaced; file is not read',
            'historical private source-association receipt paths: map provenance hashes only, not runtime inputs',
            'old application objects and private account/environment context'],
        'generator_sha256': sha(Path(__file__))
    }
    need(not args.out.exists(), 'Fresh runtime inventory output required')
    temporary = args.out.with_name('.' + args.out.name + '.pending-' + str(os.getpid()))
    temporary.write_text(json.dumps(payload, indent=2, allow_nan=False) + '\n')
    os.link(temporary, args.out)
    temporary.unlink()
    print('RUNTIME_SOURCE_INVENTORY_READY', len(rows), flush=True)


if __name__ == '__main__':
    main()

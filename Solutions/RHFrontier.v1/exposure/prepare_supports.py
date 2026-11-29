#!/usr/bin/env python3
"""Materialize the exact matched mathematical universe, never run inference."""
from __future__ import annotations
import argparse
import os
from pathlib import Path
import shutil
from common import need, pin, read, save, sha

GENERIC = {'Mathlib', 'Lean', 'Init', 'Std', 'Aesop', 'Batteries', 'Qq',
           'ProofWidgets', 'Plausible', 'ImportGraph', 'LeanSearchClient'}


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--index', type=Path, required=True)
    p.add_argument('--facts', type=Path, required=True)
    p.add_argument('--repository', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    need(not a.out.exists(), 'Fresh support root required')
    index, facts = read(a.index), read(a.facts / 'RESULT.json')
    rows = {r['module']: r for r in index['rows']}
    need(not index['missing'] and len(rows) == len(index['rows']), 'Invalid component index')
    need(set(rows) == set(facts['modules']), 'Shared fact selection differs from proof selection')
    need(facts['status'] == 'PASS_COMPLETE_SELECTED_COMPILER_STATEMENT_CORPUS_NOT_A_SOURCE_CLAIM_AUDIT',
         'Unaccepted common fact export')

    def closure(roots):
        selected = set()

        def visit(n):
            if n in selected or n.split('.')[0] in GENERIC:
                return
            need(n in rows, 'Unindexed application dependency: ' + n)
            selected.add(n)
            for dep in rows[n]['imports']:
                visit(dep)

        for name in roots:
            visit(name)
        return selected

    kernel = closure(index['kernel_roots'])
    full = closure(index['kernel_roots'] + index['D_extra_roots'])
    need(full == set(rows) and kernel < full, 'Exact condition union mismatch')
    forbidden = [n for n in kernel if n.startswith('GoldbachDirect') or
                 any(s in n for s in ['MomentAST', 'MomentExecution', 'MomentSource', 'ScalarHost'])]
    need(not forbidden, 'Source execution implementation leaked into controls: ' + repr(forbidden))
    for row in rows.values():
        need(sha(row['source']) == row['source_sha256'] and
             sha(row['object']) == row['object_sha256'], 'Changed associated source/object')
    source_paths = [
        'Solutions/RHFrontier.v1/pv/fap_signed_moments.c',
        'Solutions/RHFrontier.v1/pv/finite_psi.c',
        'Solutions/RHFrontier.v1/pv/finite_psi_endpoints.c',
        'Solutions/RHFrontier.v1/pv/population_fft_recursive_v3.c',
        'Solutions/RH080Next.v1/pv/fft/fap_fft_recursive.c',
        'Solutions/RH080Next.v1/pv/fap_scalars.c',
        'Solutions/RH080Next.v1/pv/population_norm.c',
        'Solutions/RH080Next.v1/pv/flat_population_norm.c']
    cfiles = [{'file': Path(s).name, 'source': str(a.repository / s),
               'sha256': sha(a.repository / s)} for s in source_paths]
    need(len({r['file'] for r in cfiles}) == len(cfiles), 'Collapsed C source identities')
    shared = {'status': 'PASS_IDENTICAL_COMPLETE_SELECTED_MATHEMATICAL_UNIVERSE',
              'export': facts, 'export_receipt': pin(a.facts / 'RESULT.json'),
              'component_index': pin(a.index), 'model_calls': 0,
              'algorithm_eligibility': {
                  'fap_signed_moments': 'D actual source-first; A/B/C same numerical mathematics',
                  'original_fap_fft': 'kernel provider common; old source-first wrapper not exposed',
                  'new_population_fft': 'kernel provider common; new source-first wrapper not exposed',
                  'finite_psi_C14': 'same actual source common; new source execution chain not exposed'},
              'definition_scope': 'All selected constant types and ordinary definition bodies. '
                  'Proof-valued declarations omit bodies. Ordinary data definitions can contain '
                  'proof subterms identically supplied to all arms; this is not complete proof erasure.'}
    a.out.mkdir()
    save(a.out / 'SHARED_FACTS.json', shared)
    for arm in ['A_flat', 'B_named', 'C_network', 'D_source_PV']:
        root = a.out / 'supports' / arm
        root.mkdir(parents=True)
        for file in ['FLAT_FACTS.json', 'FLAT_FACTS.txt', 'TERM_NODES.json']:
            os.link(a.facts / file, root / file)
        shutil.copyfile(a.out / 'SHARED_FACTS.json', root / 'SHARED_FACTS.json')
        for item in cfiles:
            shutil.copyfile(item['source'], root / item['file'])
        selected = set() if arm == 'A_flat' else full if arm == 'D_source_PV' else kernel
        for name in sorted(selected):
            row = rows[name]
            dest = root / 'objects' / (name.replace('.', '/') + '.olean')
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(row['object'], dest)
            if arm in ['C_network', 'D_source_PV']:
                dest = root / 'source' / (name.replace('.', '/') + '.lean')
                dest.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(row['source'], dest)
        if arm != 'A_flat':
            (root / 'NAMES.md').write_text(
                'Import FrontierPrimitivePack for the common generic mathematical ancestors, '
                'the actual original and new kernel Fourier norm bounds, and source predicates. '
                'Import FrontierMomentPack for RHFrontier.Exposure.moment_caps. '
                'The common OldFapScalars, OldBREnvelopeFact and GaussianEnvelopeFact are '
                'quantified existing-node interfaces, never axioms; final acceptance must '
                'instantiate their actual accepted original providers. '
                'Only D additionally imports FrontierMomentPVPack, with '
                'RHFrontier.Exposure.source_moment_caps.\n')
        if arm in ['C_network', 'D_source_PV']:
            save(root / 'GRAPH.json', {'nodes': [
                {'module': n, 'imports': rows[n]['imports'],
                 'source': 'source/' + n.replace('.', '/') + '.lean'} for n in sorted(selected)],
                'source_first_addition': sorted(full - kernel) if arm == 'D_source_PV' else []})
        save(root / 'EXPOSURE.json', {'condition': arm,
             'application_modules': sorted(selected), 'same_mathematical_facts': True,
             'source_first_addition': sorted(full - kernel) if arm == 'D_source_PV' else [],
             'shared_sources': cfiles, 'eligibility': shared['algorithm_eligibility']})
    save(a.out / 'RESULT.json', {'status': 'PASS_EXACT_MATCHED_SUPPORTS_NO_INFERENCE',
         'kernel_modules': len(kernel), 'D_modules': len(full),
         'source_first_addition': sorted(full - kernel), 'excluded_source_execution': forbidden,
         'shared_facts': pin(a.out / 'SHARED_FACTS.json'), 'shared_sources': cfiles,
         'index': pin(a.index), 'model_calls': 0})
    print('PASS_SUPPORTS', len(kernel), len(full))


if __name__ == '__main__':
    main()

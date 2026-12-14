"""Validate the exact original one-sided HINT cell using both native proof records."""
import argparse
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'broad/data'
KEY = 'G6.pair.dm.261.outside'
RECORD = 'evidence/hint-outside.json'
SOURCES = ('OriginalClosure/HintCoverage.lean', 'OriginalClosure/HintOutside.ml',
           'hol_bridge/HintDomain.ml', 'hol_bridge/HintDomain.lean', 'hol_bridge/Hints.lean',
           '../hol/families.ml')
EXPORTED = ('coverage-lean.txt', 'native-hints.txt')
EXPECTED = {('dm.251', 'sb.441'): 1, ('dm.261', 'sb.445'): 1, ('dm.261', 'outside'): 126}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def records(file):
    with file.open() as stream:
        return list(csv.DictReader(stream))


def partition():
    tables = {}
    for name in ('dm', 'sb'):
        rows = records(DATA / f'{name}-patterns.csv')
        tables[name] = [(r['id'], int(r['mask'], 16), int(r['value'], 16)) for r in rows]
    def first(name, word):
        return next((key for key, mask, value in tables[name] if word & mask == value), 'outside')
    counts = Counter()
    for field in range(128):
        word = 0xd503201f + 32 * field
        pair = first('dm', word), first('sb', word)
        wanted = ('dm.251', 'sb.441') if field == 0 else (
            ('dm.261', 'sb.445') if field == 34 else ('dm.261', 'outside'))
        if pair != wanted:
            raise ValueError(f'wrong original raw cell at {word:08x}')
        counts[pair] += 1
    frozen = {(r['dm_outer'], r['sb_outer']): int(r['words'])
              for r in records(DATA / 'dispatch-partition.csv') if r['dm_outer'] in {'dm.251', 'dm.261'}}
    if counts != EXPECTED or frozen != EXPECTED:
        raise ValueError('original HINT partition changed')
    return {'.'.join(k): v for k, v in sorted(counts.items())}


def current(spec):
    return {'claim': KEY, 'status': 'PROVED_UNSUPPORTED', 'absent_in': 'original s2n HOL Light',
            'original_revisions': spec['original_revisions'], 'partition': partition(),
            'raw_domain': 'w & 0xfffff01f = 0xd503201f except 0xd503201f and 0xd503245f',
            'lean': ['OriginalClosure.Hint.outside_iff', 'OriginalClosure.Hint.outside_count',
                     'OriginalClosure.Hint.raw_decode', 'OriginalClosure.Hint.original_steps',
                     'HOLBridge.DeepMind.hint_state_effects'],
            'hol': ['CLOSURE_HINT_DOMAIN', 'CLOSURE_HINT_STEP', 'CLOSURE_HINT_OUTSIDE_ALL'],
            'source_sha256': {s: digest(HERE/s) for s in SOURCES},
            'exports_sha256': {s: digest(HERE/'evidence'/s) for s in EXPORTED},
            'replay': 'python3 isa_research/semantic_closure/verify.py --replay'}


def validate(spec, row):
    if row['id'] != KEY or row['status'] != 'PROVED_UNSUPPORTED' or row['evidence'] != RECORD:
        raise ValueError('invalid HINT support receipt or target')
    if json.loads((HERE/RECORD).read_text()) != current(spec):
        raise ValueError('HINT proof or original domain differs from its receipt')


def replayed(out):
    expected = {'branch-lookahead-lean.txt': out/'OriginalClosure.BranchLookahead.log',
                'division-row-lean.txt': out/'OriginalClosure.DivisionAudit.log',
                'bcond-lean.txt': out/'OriginalClosure.TestBranchAudit.log',
                'native-bcond.txt': out/'original-kernels/native-bcond.txt',
                'comparebranch-lean.txt': out/'OriginalClosure.TestBranchAudit.log',
                'native-comparebranch.txt': out/'original-kernels/native-comparebranch.txt',
                'testbranch-lean.txt': out/'OriginalClosure.TestBranchAudit.log',
                'native-testbranch.txt': out/'original-kernels/native-testbranch.txt',
                'multiply-parent-lean.txt': out/'OriginalClosure.MultiplyParentAudit.log',
                'native-multiply-actions.txt': out/'original-kernels/native-multiply-actions.txt',
                'native-multiply-outside.txt': out/'original-kernels/native-multiply-outside.txt',
                'macc-lean.txt': out/'OriginalClosure.MultiplyAudit.log',
                'native-macc.txt': out/'original-kernels/native-macc.txt',
                'umaccl-lean.txt': out/'OriginalClosure.MultiplyAudit.log',
                'native-umaccl.txt': out/'original-kernels/native-umaccl.txt',
                'umulh-lean.txt': out/'OriginalClosure.MultiplyAudit.log',
                'native-umulh.txt': out/'original-kernels/native-umulh.txt',
                'smulh-lean.txt': out/'OriginalClosure.MultiplyAudit.log',
                'native-smulh.txt': out/'original-kernels/native-smulh.txt',
                'select-row-lean.txt': out/'OriginalClosure.SelectAudit.log',
                'native-select-row.txt': out/'original-kernels/native-select-row.txt',
                'conditional-reg-lean.txt': out/'OriginalClosure.ConditionalAudit.log',
                'conditional-imm-lean.txt': out/'OriginalClosure.ConditionalAudit.log',
                'native-conditional-imm.txt': out/'original-kernels/native-conditional-imm.txt',
                'native-conditional-reg.txt': out/'original-kernels/native-conditional-reg.txt',
                'trial-consumer-lean.txt': out/'LCMClosure.TrialAudit.log',
                'division-consumer-lean.txt': out/'LCMClosure.DivisionAudit.log',
                'shift-row-lean.txt': out/'OriginalClosure.ShiftAudit.log',
                'rounding-row-lean.txt': out/'OriginalClosure.RoundingAudit.log',
                'native-shift-row.txt': out/'original-kernels/native-shift-row.txt',
                'native-division-row.txt': out/'original-kernels/native-division-row.txt',
                'primecover-history-values.txt': out/'LCMClosure.LogAudit.log',
                'memory-row-lean.txt': out/'OriginalClosure.MemoryRow.log',
                'branch-row-lean.txt': out/'OriginalClosure.BranchAudit.log',
                'native-memory-row.txt': out/'original-kernels/native-memory-row.txt',
                'native-branch-row.txt': out/'original-kernels/native-branch-row.txt',
                'primecover-stored-cover.txt': out/'LCMClosure.StoredCover.log',
                'return-lean.txt': out/'OriginalClosure.Return.log',
                'native-return.txt': out/'original-kernels/native-return.txt',
                'primecover-native-values.txt': out/'LCMClosure.NativeEndpoint.log',
                'primecover-issued-values.txt': out/'LCMClosure.WriteAudit.log',
                'original-rows-lean.txt': out/'OriginalClosure.OriginalRows.log',
                'native-dispatch.txt': out/'original-kernels/native-dispatch.txt',
                'native-fftbranch.txt': out/'original-kernels/native-fftbranch.txt',
                'fft-guard-values.txt': out/'OriginalClosure.FFTAudit.log',
                'native-hints.txt': out/'original-kernels/native-hints.txt',
                'native-logical.txt': out/'original-kernels/native-logical.txt',
                'native-fftmask.txt': out/'original-kernels/native-fftmask.txt',
                'coverage-lean.txt': out/'OriginalClosure.CoverageAudit.log'}
    for name, result in expected.items():
        if (HERE/'evidence'/name).read_bytes() != result.read_bytes():
            raise ValueError(f'fresh kernels produced different elaborated statements for {name}')
    print('Checked exact original HINT complement and 16 logical-immediate alias theorems.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replayed', type=Path, required=True)
    replayed(parser.parse_args().replayed)

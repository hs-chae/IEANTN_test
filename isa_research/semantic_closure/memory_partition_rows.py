"""Bind twelve complete original dispatch rows to the typed memory partition."""
from collections import Counter
import csv
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'broad/data'
RECORD = 'evidence/immediate-partition.json'
LEAN = 'evidence/immediate-partition-lean.txt'
NATIVE = 'evidence/native-immediate-partition.txt'
NATIVE_RECEIPT = 'hol_bridge/replay-4d51f91d.json'
DOMAIN = 0x3f000000, 0x39000000
PREFETCH = 0xffc00000, 0xf9800000
SB = {336: (0xbf800000, 0xb9000000), 347: (0xff800000, 0x39000000),
      367: (0xff800000, 0x79000000), 392: (0xff800000, 0x39800000),
      413: (0xff800000, 0x79800000)}
PREFIX = 0xffc00000
TAIL = 1 << 22
PAIR_OUTSIDE = {'G6.pair.dm.613.outside', 'G6.pair.dm.668.outside'}
KEYS = PAIR_OUTSIDE | {'G6.dm.613.ffc00000.f9800000', 'G6.dm.668.3f000000.39000000'}
for number, (mask, value) in SB.items():
    if number != 336:
        KEYS.update((f'G6.pair.dm.668.sb.{number}', f'G6.sb.{number}.{mask:08x}.{value:08x}'))

CERTIFICATES = {
    'narrow-memory-formulas.cert': ('narrow_memory_formulas_sha256',
        ['bnStore', 'bnLoad', 'bsX', 'bsW', 'hnStore', 'hnLoad', 'hsX', 'hsW']),
    'imm-memory-formulas.cert': ('immediate_memory_formulas_sha256', ['immXstr', 'immXldr', 'immWstr', 'immWldr']),
    'outside-memory-formulas.cert': ('outside_memory_formulas_sha256', ['outsideMem']),
}


def records(path):
    with path.open() as file:
        return list(csv.DictReader(file))


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def first_prefix(table, value):
    """Every one of the 2^22 tails must select the same original outer row."""
    for name, mask, pattern in table:
        if ((pattern ^ value) & mask & PREFIX) == 0:
            if mask & ~PREFIX:
                raise ValueError(f'{name} splits the low fields of prefix {value:08x}')
            return name
    return 'outside'


def selectors():
    tables = {}
    for side in ('dm', 'sb'):
        rows = records(DATA / (side + '-patterns.csv'))
        tables[side] = [(r['id'], int(r['mask'], 16), int(r['value'], 16)) for r in rows]
    expected_masks = {'dm.668': DOMAIN, 'dm.613': PREFETCH, **{f'sb.{k}': v for k, v in SB.items()}}
    for name, mask in expected_masks.items():
        if [(m, v) for n, m, v in tables[name[:2]] if n == name] != [mask]:
            raise ValueError(f'changed source selector {name}')
    counts = Counter()
    for high in range(1024):
        word = high << 22
        if word & DOMAIN[0] != DOMAIN[1]:
            continue
        actual = tuple(first_prefix(tables[s], word) for s in ('dm', 'sb'))
        expected_dm = 'dm.613' if word & PREFETCH[0] == PREFETCH[1] else 'dm.668'
        matches = [f'sb.{k}' for k, (m, v) in SB.items() if word & m == v]
        if len(matches) > 1 or actual != (expected_dm, next(iter(matches), 'outside')):
            raise ValueError(f'original selector differs from checked physical partition at {word:08x}')
        counts[actual] += TAIL
    original = [(r['dm_outer'], r['sb_outer'], int(r['words'])) for r in records(DATA/'dispatch-partition.csv')
                if r['dm_outer'] in {'dm.668', 'dm.613'} or r['sb_outer'] in {f'sb.{k}' for k in SB}]
    if sorted(original) != sorted((dm, sb, count) for (dm, sb), count in counts.items()):
        raise ValueError('source dispatch pairs or outer domains differ from their frozen census')
    return {dm+'.'+sb: n for (dm, sb), n in sorted(counts.items())}


def normalized_native(directory):
    """The complete original kernel-reconstructed formulas in exact binder order."""
    parts = []
    for name, (_, roots) in CERTIFICATES.items():
        lines = (directory / name).read_text().splitlines()
        if [line.split()[0] for line in lines] != roots:
            raise ValueError(f'missing, reordered or extra source formula in {name}')
        parts.extend(lines)
    return '\n'.join(parts)+'\n'


def replayed(out):
    if (out/'OriginalClosure.ImmediatePartitionAudit.log').read_bytes() != (HERE/LEAN).read_bytes():
        raise ValueError('Lean whole-word types, axioms or proof dependencies changed')
    if normalized_native(out/'original-kernels') != (HERE/NATIVE).read_text():
        raise ValueError('original HOL complete successor formulas changed')


def receipt(spec):
    counts = selectors()
    native = json.loads((HERE/NATIVE_RECEIPT).read_text())
    pins = {'dm': 'arm64_semantics', 'sb': 's2n_bignum', 'hol': 'hol_light'}
    if native['kernels'] != ['lean', 'hol'] or any(
            native['revisions'][key] != spec['original_revisions'][value] for key, value in pins.items()):
        raise ValueError('incorrect source kernels or revisions for the memory partition')
    if normalized_native(HERE/'hol_bridge') != (HERE/NATIVE).read_text():
        raise ValueError('original memory formulas differ from the exact native record')
    for name, (field, _) in CERTIFICATES.items():
        if native[field] != digest(HERE/'hol_bridge'/name):
            raise ValueError(f'wrong immutable kernel certificate digest for {name}')
    sources = ['OriginalClosure/ImmediatePartitionAudit.lean', NATIVE_RECEIPT, LEAN, NATIVE]
    files = ['ImmediateMemoryPartition.lean', 'PhysicalFormula.ml', 'PhysicalLanguage.lean', 'physical_emit.py',
             'ImmMemory.ml', 'NarrowMemory.ml', 'MemoryOutside.ml',
             'RegMemoryDispatch.lean', 'MemoryPermissions.lean', 'StatePorts.lean', 'StatePorts.ml',
             'EventPorts.lean', 'EventPorts.ml', 'Word32Bus.lean', 'RowSimulation.lean']
    for group, names in [
        ('ImmMemory', ['Decode', 'Action', 'FormulaTerms', 'FormulaTokens', 'FormulaTransfer', 'Comparison']),
        ('NarrowMemory', ['Decode', 'Action', 'FormulaTerms', 'FormulaTokens', 'Transfer', 'Comparison']),
        ('MemoryOutside', ['Decode', 'Terms', 'Tokens', 'Comparison']),
    ]:
        files.extend(group + part + '.lean' for part in names)
    sources.extend('hol_bridge/'+name for name in files + list(CERTIFICATES))
    return {'original_revisions': spec['original_revisions'], 'obligations': sorted(KEYS),
            'raw_words': sum(counts.values()), 'effective_dm668_words': sum(n for k, n in counts.items() if k.startswith('dm.668.')),
            'pair_words': counts, 'native_roots': [r for _, roots in CERTIFICATES.values() for r in roots],
            'source_sha256': {name: digest(HERE/name) for name in sources},
            'replay': 'python3 isa_research/semantic_closure/verify.py --replay'}


def validate(spec, row):
    key = row['id']
    status = 'PROVED_UNSUPPORTED' if key in PAIR_OUTSIDE else 'PROVED_DISCREPANCY'
    if key not in KEYS or row['status'] != status or row['evidence'] != RECORD:
        raise ValueError('incorrect whole memory partition obligation '+key)
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('whole original immediate-memory receipt changed')

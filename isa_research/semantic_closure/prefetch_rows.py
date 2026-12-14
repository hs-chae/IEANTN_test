"""Validate all unscaled and register-offset prefetch words against original roots."""
import json
from pathlib import Path

from memory_partition_rows import digest, records

HERE = Path(__file__).resolve().parent
DATA = HERE.parent / 'broad/data'
MASK = 0xffe00c00
ROWS = {'dm.621': 0xf8800000, 'dm.625': 0xf8a00800}
OUTSIDE = {'G6.pair.'+k+'.outside' for k in ROWS}
KEYS = OUTSIDE | {f'G6.{k}.{MASK:08x}.{v:08x}' for k,v in ROWS.items()}
RECORD = 'evidence/prefetch.json'
NATIVE = 'hol_bridge/replay-e9c3950b.json'
CERT = 'hol_bridge/prefetch-formulas.cert'
LEAN = 'evidence/prefetch-lean.txt'
HOL = 'evidence/native-prefetch.txt'


def original_outside_cubes(rows, cube_mask):
    pair_size = 1 << (32 - cube_mask.bit_count())
    for dm, expected in rows.items():
        for side in ('dm', 'sb'):
            table = records(DATA/(side+'-patterns.csv'))
            for row in table:
                mask, value = int(row['mask'],16), int(row['value'],16)
                if ((expected ^ value) & cube_mask & mask) != 0:
                    continue
                if (side, row['id'], mask, value) != ('dm', dm, cube_mask, expected):
                    raise ValueError(f'original selector {row["id"]} overlaps prefetch cube {dm}')
                break
            else:
                if side == 'dm':
                    raise ValueError(f'missing original selector {dm}')
        pairs = [(row['sb_outer'], int(row['words'])) for row in records(DATA/'dispatch-partition.csv')
                 if row['dm_outer'] == dm]
        if pairs != [('outside', pair_size)]:
            raise ValueError(f'changed original prefetch domain {dm}')
    return {key: pair_size for key in rows}


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    cert = HERE/CERT
    if native['kernels'] != ['lean','hol'] or any(native['revisions'][k] != spec['original_revisions'][name]
        for k, name in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original prefetch sources or kernels')
    if native['prefetch_formulas_sha256'] != digest(cert) or cert.read_bytes() != (HERE/HOL).read_bytes() or [
        line.split()[0] for line in cert.read_text().splitlines()] != ['prfum','prfmReg']:
        raise ValueError('original prefetch formula changed')
    files = [NATIVE,CERT,LEAN,HOL,'OriginalClosure/PrefetchAudit.lean'] + ['hol_bridge/'+f for f in (
        'Prefetch.ml','PrefetchTokens.lean','PrefetchTerms.lean','PrefetchDecode.lean','PrefetchComparison.lean',
        'PrefetchAddress.lean','PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py','StatePorts.lean',
        'RegMemoryDispatch.lean','MemoryOutsideComparison.lean','FamilyAction.lean','FamilyDecode.lean')]
    return {'obligations':sorted(KEYS), 'original_revisions':spec['original_revisions'], 'pair_words':original_outside_cubes(ROWS, MASK),
            'native_roots':['prfum','prfmReg'], 'linux_register_reserved':262144, 'linux_register_prefetch':262144,
            'sha256':{f:digest(HERE/f) for f in files}, 'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if (out/'OriginalClosure.PrefetchAudit.log').read_bytes() != (HERE/LEAN).read_bytes() or (
        out/'original-kernels/prefetch-formulas.cert').read_bytes() != (HERE/HOL).read_bytes():
        raise ValueError('exact original prefetch proof export changed')


def validate(spec,row):
    key = row['id']
    status = 'PROVED_UNSUPPORTED' if key in OUTSIDE else 'PROVED_DISCREPANCY'
    if key not in KEYS or row['status'] != status or row['evidence'] != RECORD:
        raise ValueError('incorrect prefetch obligation '+key)
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('original prefetch receipt changed')

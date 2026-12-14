"""Audit entire pre/post-indexed W/X cells, physical aliases included."""
import json
from pathlib import Path

from memory_partition_rows import DATA, digest, records

HERE = Path(__file__).resolve().parent
ROWS = {332: (0xbfa00c00, 0xb8000400), 334: (0xbfa00c00, 0xb8000c00)}
DM = 'dm.679'
KEYS = {f'G6.pair.{DM}.sb.{k}' for k in ROWS} | {
    f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD = 'evidence/writeback.json'
LEAN = 'evidence/writeback-lean.txt'
HOL = 'evidence/native-writeback.txt'
NATIVE = 'hol_bridge/replay-c29b6342.json'
CERT = 'hol_bridge/writeback-formulas.cert'


def shared_cubes(dm, rows):
    """Reject any earlier intersecting selector and any split inside a claimed raw cube."""
    pairs = {}
    for k,(mask,value) in rows.items():
        sb = f'sb.{k}'
        for side,expected in [('sb',sb),('dm',dm)]:
            for row in records(DATA/(side+'-patterns.csv')):
                m,v = int(row['mask'],16),int(row['value'],16)
                if (v ^ value) & m & mask:
                    continue
                if row['id'] != expected or (m & mask) != m or (side == 'sb' and (m,v) != (mask,value)):
                    raise ValueError(f'original selector {row["id"]} intersects {sb} before covering {expected}')
                break
            else:
                raise ValueError(f'missing original {side} selector at {sb}')
        size = 1 << (32-mask.bit_count())
        census = [(r['dm_outer'],int(r['words'])) for r in records(DATA/'dispatch-partition.csv') if r['sb_outer']==sb]
        if census != [(dm,size)]:
            raise ValueError(f'frozen dispatch partition no longer equals the entire {sb} cube')
        pairs[dm+'.'+sb] = size
    return pairs


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    cert = HERE/CERT
    roots = [pre+w+op for pre in ['post','pre'] for w in ['W','X'] for op in ['str','ldr']]
    if native['kernels'] != ['lean','hol'] or any(native['revisions'][k] != spec['original_revisions'][name]
            for k,name in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original writeback sources or kernels')
    if (native['writeback_formulas_sha256'] != digest(cert) or cert.read_bytes() != (HERE/HOL).read_bytes()
            or [line.split()[0] for line in cert.read_text().splitlines()] != roots):
        raise ValueError('original writeback formulas changed')
    files = [NATIVE,CERT,LEAN,HOL,'OriginalClosure/WritebackAudit.lean'] + ['hol_bridge/'+f for f in (
        'WritebackPorts.ml','WritebackMemory.ml','WritebackTokens.lean','WritebackTerms.lean','WritebackDecode.lean',
        'WritebackAction.lean','WritebackTransfer.lean','WritebackComparison.lean','PhysicalLanguage.lean',
        'PhysicalFormula.ml','physical_emit.py','StatePorts.lean','EventPorts.lean','MemoryPermissions.lean',
        'RegMemoryDispatch.lean','Word32Bus.lean','RegMemoryFormulaTransfer.lean')]
    pairs = shared_cubes(DM,ROWS)
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'pair_words':pairs,
            'raw_words':sum(pairs.values()),'same_gpr_aliases_per_cell':2*2*512*31,'native_roots':roots,
            'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.WritebackAudit.log').read_bytes() != (HERE/LEAN).read_bytes()
            or (out/'original-kernels/writeback-formulas.cert').read_bytes() != (HERE/HOL).read_bytes()):
        raise ValueError('exact original writeback proof evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status'] != 'PROVED_DISCREPANCY' or row['evidence'] != RECORD:
        raise ValueError('incorrect complete writeback obligation '+row['id'])
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('original writeback receipt changed')

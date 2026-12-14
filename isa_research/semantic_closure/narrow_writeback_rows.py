"""Audit the eight complete narrow indexed cells and their full signed-imm9 partition."""
import json
from pathlib import Path

from memory_partition_rows import DATA, digest, records
from writeback_rows import shared_cubes

HERE = Path(__file__).resolve().parent
ROWS = {k: (0xffa00c00, v) for k, v in [
    (343,0x38000400),(345,0x38000c00),(362,0x78000400),(364,0x78000c00),
    (387,0x38800400),(389,0x38800c00),(408,0x78800400),(410,0x78800c00)]}
KEYS = {f'G6.pair.dm.679.sb.{k}' for k in ROWS} | {f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD = 'evidence/narrow-writeback.json'
LEAN = 'evidence/narrow-writeback-lean.txt'
HOL = 'evidence/native-narrow-writeback.txt'
NATIVE = 'hol_bridge/replay-3fe99696.json'
CERTS = {
    'writeback-formulas.cert': ('writeback_formulas_sha256',
        [p+w+b for p in ['post','pre'] for w in ['W','X'] for b in ['str','ldr']]),
    'narrow-writeback-formulas.cert': ('narrow_writeback_formulas_sha256',
        [p+h+b for p in ['post','pre'] for h in ['B','H'] for b in ['store','load','signedX','signedW']]),
    'writeback-outside-formulas.cert': ('writeback_outside_formulas_sha256', ['outsideWB'])}


def native_text(directory):
    formulas = []
    for name,(_,roots) in CERTS.items():
        lines = (directory/name).read_text().splitlines()
        if [line.split()[0] for line in lines] != roots:
            raise ValueError('changed guard, successor, order or number of native roots in '+name)
        formulas += lines
    return '\n'.join(formulas)+'\n'


def outside_coverage():
    mask, value = 0xbfa00400, 0xb8800400
    for side in ['dm','sb']:
        hits = [(r['id'],int(r['mask'],16)) for r in records(DATA/(side+'-patterns.csv'))
                if not ((value ^ int(r['value'],16)) & mask & int(r['mask'],16))]
        if hits != ([('dm.679',0x3f000000)] if side == 'dm' else []):
            raise ValueError('original signed W/X complement is no longer wholly outside SB and inside DM 679')
    return 1 << (32-mask.bit_count())


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    if native['kernels'] != ['lean','hol'] or any(native['revisions'][k] != spec['original_revisions'][name]
            for k,name in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original signed-imm9 sources or kernels')
    if native_text(HERE/'hol_bridge') != (HERE/HOL).read_text() or any(
            native[key] != digest(HERE/'hol_bridge'/name) for name,(key,_) in CERTS.items()):
        raise ValueError('original signed-imm9 formulas changed')
    files = [NATIVE,LEAN,HOL,'OriginalClosure/NarrowWritebackAudit.lean']
    modules = ['WritebackPorts.ml','WritebackMemory.ml','NarrowWriteback.ml','WritebackOutside.ml',
               'NarrowMemory.ml','NarrowMemoryTransfer.lean','WritebackPartition.lean','WritebackAction.lean',
               'PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py','StatePorts.lean','EventPorts.lean',
               'MemoryPermissions.lean','RegMemoryDispatch.lean']+list(CERTS)
    for stem, parts in [('Writeback', ['Tokens','Terms','Decode','Transfer','Comparison']),
                        ('NarrowWriteback', ['Tokens','Terms','Decode','Action','Transfer','Comparison']),
                        ('WritebackOutside', ['Tokens','Terms','Decode','Comparison'])]:
        modules.extend(stem+part+'.lean' for part in parts)
    files.extend('hol_bridge/'+name for name in modules)
    sizes = shared_cubes('dm.679',ROWS)
    wide = shared_cubes('dm.679',{332:(0xbfa00c00,0xb8000400),334:(0xbfa00c00,0xb8000c00)})
    outside = outside_coverage()
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'pair_words':sizes,
            'raw_words':sum(sizes.values())+sum(wide.values())+outside,'narrow_words':sum(sizes.values()),
            'narrow_aliases_per_cell':2*512*31,'wide_shared_words':sum(wide.values()),'original_outside_words':outside,
            'linux_outside_ldrsw':2*512*(32*32-31),'linux_outside_reserved_or_alias':outside-2*512*(32*32-31),
            'native_roots':[r for _,roots in CERTS.values() for r in roots],
            'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.NarrowWritebackAudit.log').read_bytes() != (HERE/LEAN).read_bytes()
            or native_text(out/'original-kernels') != (HERE/HOL).read_text()):
        raise ValueError('exact original signed-imm9 proof evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status'] != 'PROVED_DISCREPANCY' or row['evidence'] != RECORD:
        raise ValueError('incorrect complete narrow writeback obligation '+row['id'])
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('original narrow writeback receipt changed')

"""Bind the five original shared unscaled memory cells and complete raw partition."""
import json
from pathlib import Path

from memory_partition_rows import DATA, digest, records
from writeback_rows import shared_cubes

HERE = Path(__file__).resolve().parent
ROWS = {513:(0xbfa00c00,0xb8000000),517:(0xffa00c00,0x38000000),521:(0xffa00c00,0x78000000),
        525:(0xffa00c00,0x38800000),529:(0xffa00c00,0x78800000)}
KEYS = {f'G6.pair.dm.679.sb.{k}' for k in ROWS} | {f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD = 'evidence/unscaled.json'
NATIVE = 'hol_bridge/replay-f88d830b.json'
LEAN = 'evidence/unscaled-lean.txt'
HOL = 'evidence/native-unscaled.txt'
CERTS = {'unscaled-formulas.cert':('unscaled_formulas_sha256',
    ['u'+h+b for h in ['B','H'] for b in ['store','load','signedX','signedW']]+
    ['u'+w+b for w in ['W','X'] for b in ['store','load']]),
    'unscaled-outside-formulas.cert':('unscaled_outside_formulas_sha256',['outsideUnscaled'])}


def native_text(directory):
    lines = []
    for name,(_,roots) in CERTS.items():
        part = (directory/name).read_text().splitlines()
        if [line.split()[0] for line in part] != roots:
            raise ValueError('incomplete original unscaled formulas')
        lines.extend(part)
    return '\n'.join(lines)+'\n'


def outside_selectors():
    mask, val = 0xbfa00c00, 0xb8800000
    for side in ['dm','sb']:
        hits = [(r['id'],int(r['mask'],16),int(r['value'],16)) for r in records(DATA/(side+'-patterns.csv'))
                if not ((int(r['value'],16)^val) & mask & int(r['mask'],16))]
        if hits != ([('dm.621',0xffe00c00,0xf8800000),('dm.679',0x3f000000,0x38000000)] if side=='dm' else []):
            raise ValueError('changed original first-match selectors over unsupported unscaled words')
    return 1 << (32-mask.bit_count())


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    if native['kernels'] != ['lean','hol'] or any(native['revisions'][key] != spec['original_revisions'][name]
            for key,name in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect source kernels or pins for unscaled memory')
    if native_text(HERE/'hol_bridge') != (HERE/HOL).read_text() or any(
            native[key] != digest(HERE/'hol_bridge'/name) for name,(key,_) in CERTS.items()):
        raise ValueError('original unscaled raw formulas changed')
    files = [NATIVE,LEAN,HOL,'OriginalClosure/UnscaledAudit.lean']
    modules = ['Unscaled.ml','UnscaledOutside.ml','NarrowMemory.ml','WritebackMemory.ml','ImmMemory.ml',
        'ImmMemoryFormulaTransfer.lean','NarrowMemoryTransfer.lean','PhysicalLanguage.lean','PhysicalFormula.ml',
        'physical_emit.py','StatePorts.lean','MemoryPermissions.lean','RegMemoryDispatch.lean']+list(CERTS)
    modules.extend('Unscaled'+part+'.lean' for part in ['Tokens','Terms','OutsideTokens','OutsideTerms','Decode','Action',
                    'Transfer','Comparison','Entries'])
    files.extend('hol_bridge/'+name for name in modules)
    sizes=shared_cubes('dm.679',ROWS)
    outside=outside_selectors()
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'pair_words':sizes,
            'raw_words':sum(sizes.values())+outside,'outside_words':outside,'outside_ldursw':2**19,
            'outside_prfum':2**19,'outside_reserved':2**20,'effective_dm679_unscaled':sum(sizes.values())+outside-2**19,
            'native_roots':[r for _,roots in CERTS.values() for r in roots],'sha256':{f:digest(HERE/f) for f in files},
            'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.UnscaledAudit.log').read_bytes() != (HERE/LEAN).read_bytes()
            or native_text(out/'original-kernels') != (HERE/HOL).read_text()):
        raise ValueError('exact original unscaled proof evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_DISCREPANCY' or row['evidence']!=RECORD:
        raise ValueError('invalid unscaled source obligation '+row['id'])
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('unscaled receipt mismatch')

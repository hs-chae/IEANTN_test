"""Bind the complete original register-offset grid and twelve narrow SB selectors."""
from collections import Counter
import json
from pathlib import Path

from memory_partition_rows import DATA, digest, records
from writeback_rows import shared_cubes

HERE = Path(__file__).resolve().parent
ROWS = {
    350: (0xffa0fc00, 0x38206800), 354: (0xffa0ec00, 0x38204800), 357: (0xffa0ec00, 0x3820c800),
    371: (0xffa0ec00, 0x78206800), 377: (0xffa0ec00, 0x78204800), 381: (0xffa0ec00, 0x7820c800),
    396: (0xffa0ec00, 0x38a06800), 400: (0xffa0ec00, 0x38a04800), 403: (0xffa0ec00, 0x38a0c800),
    417: (0xffa0ec00, 0x78a06800), 423: (0xffa0ec00, 0x78a04800), 427: (0xffa0ec00, 0x78a0c800),
}
KEYS = {f'G6.pair.dm.679.sb.{k}' for k in ROWS} | {f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD = 'evidence/register-grid.json'
NATIVE = 'hol_bridge/replay-ff4dbad4.json'
LEAN = 'evidence/register-grid-lean.txt'
HOL = 'evidence/native-register-grid.txt'
NARROW = ['r'+h+op+opt+s for h in ['B','H'] for op in ['store','load','signedX','signedW']
          for opt in ['UXTW','X','SXTW'] for s in ['S0','S1'] if (h,op,opt,s) not in
          [('B','store','X','S1'),('B','load','X','S1')]]
CERTS = {'narrow-register-formulas.cert': ('narrow_register_formulas_sha256', NARROW),
         'reg-memory-formulas.cert': ('register_memory_formulas_sha256',
            [w+op+s for w in ['x','w'] for op in ['str','ldr'] for s in ['0','3' if w=='x' else '2']]),
         'register-outside-formulas.cert': ('register_outside_formulas_sha256',
            ['badOption','xSigned','wideWIndex','wideSignedOp','byteXScale'])}


def native_text(directory):
    lines = []
    for name,(_,roots) in CERTS.items():
        part = (directory/name).read_text().splitlines()
        if [line.split()[0] for line in part] != roots:
            raise ValueError('incomplete original register-offset roots: '+name)
        lines.extend(part)
    return '\n'.join(lines)+'\n'


def grid_counts():
    table = {side:[(r['id'],int(r['mask'],16),int(r['value'],16))
                   for r in records(DATA/(side+'-patterns.csv'))] for side in ['dm','sb']}
    same = Counter()
    census = Counter()
    for size in range(4):
        for op in range(4):
            for option in range(8):
                for scale in range(2):
                    # The three arbitrary register fields are absent from every intersecting selector.
                    fixed = 0xffe0fc00
                    value = 0x38200800 | size<<30 | op<<22 | option<<13 | scale<<12
                    matches = {}
                    for side,selectors in table.items():
                        hit = next(((k,m) for k,m,v in selectors if not ((v^value)&fixed&m)),('outside',0))
                        if hit[1] & fixed != hit[1]:
                            raise ValueError('selector splits a claimed three-register cell: '+hit[0])
                        matches[side] = hit[0]
                    dm,sb = matches['dm'],matches['sb']
                    if dm != ('dm.625' if (size,op)==(3,2) else 'dm.679'):
                        raise ValueError('earlier original Linux dispatch changed')
                    native = sb != 'outside'
                    linux = bool(option&2) and (size!=0 or scale==0) and (size<2 or op!=3)
                    same[('both' if linux else 'native_only') if native else ('linux_only' if linux else 'neither')] += 2**15
                    census[(dm,sb)] += 2**15
    return dict(same),census


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    if native['kernels'] != ['lean','hol'] or any(native['revisions'][k] != spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original register-offset models or kernels')
    if native_text(HERE/'hol_bridge') != (HERE/HOL).read_text() or any(
            native[key] != digest(HERE/'hol_bridge'/f) for f,(key,_) in CERTS.items()):
        raise ValueError('changed original native register-offset formulas')
    files = [NATIVE,LEAN,HOL,'OriginalClosure/RegisterGridAudit.lean']
    modules = ['NarrowRegister.ml','RegisterOutside.ml','RegMemoryPath.ml','PhysicalLanguage.lean','PhysicalFormula.ml',
               'physical_emit.py','UnscaledDecode.lean','UnscaledAction.lean','NarrowMemoryTransfer.lean',
               'RegMemoryFormulaTransfer.lean','RegMemoryDispatch.lean','MemoryPermissions.lean']+list(CERTS)
    modules += ['NarrowRegister'+p+'.lean' for p in ['Tokens','Terms','Transfer']]
    modules += ['RegisterOutside'+p+'.lean' for p in ['Tokens','Terms']]
    modules += ['RegisterGrid'+p+'.lean' for p in ['Decode','Action','Partition','Comparison','Entries']]
    files.extend('hol_bridge/'+f for f in modules)
    pairs = shared_cubes('dm.679',ROWS)
    classes,census = grid_counts()
    if (classes != {'both':1441792,'native_only':327680,'linux_only':1703936,'neither':4915200}
            or any(census['dm.679','sb.'+str(n)]!=pairs['dm.679.sb.'+str(n)] for n in ROWS)
            or census['dm.679','outside']!=6094848 or census['dm.625','outside']!=524288
            or census['dm.679','sb.339']!=262144):
        raise ValueError('frozen original dispatch disagrees with kernel register grid counts')
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'pair_words':pairs,
            'raw_words':sum(classes.values()),'decoded_classes':classes,'effective_outside_words':census['dm.679','outside'],
            'early_prefetch_words':census['dm.625','outside'],'native_roots':[r for _,roots in CERTS.values() for r in roots],
            'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.RegisterGridAudit.log').read_bytes() != (HERE/LEAN).read_bytes()
            or native_text(out/'original-kernels') != (HERE/HOL).read_text()):
        raise ValueError('exact original register-offset evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_DISCREPANCY' or row['evidence']!=RECORD:
        raise ValueError('incorrect complete register-offset row '+row['id'])
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('register-offset receipt mismatch')

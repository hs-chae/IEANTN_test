"""Bind every original DM679 first-match pair to the 99-root, six-mode kernel theorem."""
from collections import Counter
import json
from pathlib import Path

from memory_partition_rows import DATA, digest, records
from narrow_writeback_rows import CERTS as WB_CERTS
from register_grid_rows import CERTS as REG_CERTS
from unscaled_rows import CERTS as UNSCALED_CERTS

HERE = Path(__file__).resolve().parent
OUTSIDE = 'G6.pair.dm.679.outside'
OUTER = 'G6.dm.679.3f000000.38000000'
KEYS = {OUTSIDE,OUTER}
RECORD = 'evidence/addressing.json'
NATIVE = 'hol_bridge/replay-30c7ac5a.json'
LEAN = 'evidence/addressing-lean.txt'
HOL = 'evidence/native-addressing.txt'
CERTS = {**WB_CERTS,**UNSCALED_CERTS,**REG_CERTS,
         'memory-reserved-formulas.cert':('memory_reserved_formulas_sha256',['unusedImm9','unusedReg'])}


def native_text(directory):
    lines = []
    for cert,(_,roots) in CERTS.items():
        part = (directory/cert).read_text().splitlines()
        if [line.split()[0] for line in part]!=roots:
            raise ValueError('incomplete original addressing roots in '+cert)
        lines.extend(part)
    if len(lines)!=99:
        raise ValueError('expected ninety-nine original addressing propositions')
    return '\n'.join(lines)+'\n'


def partition():
    tables = {side:[(r['id'],int(r['mask'],16),int(r['value'],16))
                    for r in records(DATA/(side+'-patterns.csv'))] for side in ['sb','dm']}
    pairs,earlier,missing = Counter(),Counter(),Counter()
    for j in range(2048):
        # All included first-match decisions must allow the three physical register fields.
        r = (j>>9)<<30 | 0x38000000 | ((j>>6)&7)<<21 | (j&63)<<10
        mask = 0xffe0fc00
        def first(side):
            for k,m,v in tables[side]:
                if (r^v)&mask&m:
                    continue
                if m&mask!=m:
                    raise ValueError('original selector depends on an omitted register: '+k)
                return k
            return 'outside'
        dm=first('dm')
        if dm!='dm.679':
            earlier[dm]+=2**15
            continue
        sb=first('sb')
        pairs[sb]+=2**15
        if sb=='outside':
            index,tag=(r>>21)&1,(r>>10)&3
            mode = (['atomic','reserved_register','register','reserved_register'] if index else
                    ['unscaled','writeback','reserved_immediate','writeback'])[tag]
            missing[mode]+=2**15
    frozen = {r['sb_outer']:int(r['words']) for r in records(DATA/'dispatch-partition.csv') if r['dm_outer']=='dm.679'}
    if (pairs!=frozen or sum(pairs.values())!=57671680 or pairs['outside']!=37027840 or len(pairs)!=29
            or earlier!= {'dm.638':8388608,'dm.621':524288,'dm.625':524288}
            or missing!={'writeback':4194304,'unscaled':1572864,'register':6094848,
                'reserved_immediate':8388608,'reserved_register':16777216}):
        raise ValueError('complete original first-match census changed')
    return dict(pairs),dict(earlier),dict(missing)


def receipt(spec):
    native = json.loads((HERE/NATIVE).read_text())
    if native['kernels']!=['lean','hol'] or any(native['revisions'][k]!=spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect addressing source kernels or pins')
    if native_text(HERE/'hol_bridge')!=(HERE/HOL).read_text() or any(
            native[key]!=digest(HERE/'hol_bridge'/f) for f,(key,_) in CERTS.items()):
        raise ValueError('original binder-ordered addressing formulas changed')
    files=[NATIVE,LEAN,HOL,'OriginalClosure/AddressingAudit.lean']
    modules=['RegisterOutside.ml','MemoryReserved.ml','MemoryReservedTokens.lean','MemoryReservedTerms.lean',
        'MemoryReservedDecode.lean','MemoryReservedComparison.lean','AddressingPartition.lean','AddressingComparison.lean',
        'AddressingOutside.lean','AddressingCounts.lean','WritebackPartition.lean','UnscaledComparison.lean',
        'RegisterGridComparison.lean','StatePorts.lean','RegMemoryDispatch.lean','PhysicalFormula.ml','PhysicalLanguage.lean',
        'physical_emit.py']+list(CERTS)
    files.extend('hol_bridge/'+f for f in modules)
    pairs,earlier,missing=partition()
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'raw_words':67108864,
        'effective_words':sum(pairs.values()),'original_pairs':pairs,'earlier_dispatch':earlier,'outside_by_mode':missing,
        'native_roots':[r for _,roots in CERTS.values() for r in roots],'sha256':{f:digest(HERE/f) for f in files},
        'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.AddressingAudit.log').read_bytes()!=(HERE/LEAN).read_bytes()
            or native_text(out/'original-kernels')!=(HERE/HOL).read_text()):
        raise ValueError('exact original addressing proof evidence changed')


def validate(spec,row):
    status='PROVED_UNSUPPORTED' if row['id']==OUTSIDE else 'PROVED_DISCREPANCY'
    if row['id'] not in KEYS or row['status']!=status or row['evidence']!=RECORD:
        raise ValueError('incorrect complete original addressing obligation '+row['id'])
    if receipt(spec)!=json.loads((HERE/RECORD).read_text()):
        raise ValueError('original addressing receipt mismatch')

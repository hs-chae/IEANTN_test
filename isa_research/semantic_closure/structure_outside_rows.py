"""Bind complete BARE and POST AdvSIMD first-match masks to their native outside pair."""
import json
from collections import Counter
from pathlib import Path

from memory_partition_rows import DATA, digest, records

HERE=Path(__file__).resolve().parent
KEYS={'G6.pair.dm.949.outside'}
RECORD='evidence/structure-outside.json'
LEAN='evidence/structure-outside-lean.txt'
HOL='evidence/native-structure-outside.txt'
NATIVE='hol_bridge/replay-f0d73bec.json'
CERT='hol_bridge/structure-outside-formulas.cert'
ROOTS=['structCtoF','structOneNine','structThreeEleven','structFive','structZero','structDPair','structTripleNoPost']+[
    'structPairRm'+str(i) for i in range(5)]


def partition():
    dm=list(records(DATA/'dm-patterns.csv')); sb=list(records(DATA/'sb-patterns.csv'))
    guards=[(int(r['mask'],16),int(r['value'],16)) for r in dm if r['id']=='dm.949']
    if guards!=[(0xbfbf0000,0x0c000000),(0xbfa00000,0x0c800000)]:
        raise ValueError('original AdvSIMD structure selectors changed')
    pairs=Counter()
    for wb in [False,True]:
        for rm in range(32 if wb else 1):
            for q in [False,True]:
                for op in range(16):
                    w=0x0c000000|q<<30|wb<<23|rm<<16|op<<12
                    fixed=0xffbff000
                    def first(rows):
                        for r in rows:
                            m,v=int(r['mask'],16),int(r['value'],16)
                            if not ((v^w)&fixed&m):
                                if fixed&m!=m:
                                    raise ValueError('original SIMD row splits a load/size/base/target field')
                                return r['id']
                        return 'outside'
                    if first(dm)!='dm.949':
                        raise ValueError('changed original AdvSIMD first-match dispatch')
                    b=first(sb)
                    supported=op in [2,6,7] or (op==10 and q) or (op==4 and wb) or (op==8 and (not wb or rm==31))
                    if supported!=(b!='outside'):
                        raise ValueError('original AdvSIMD selector differs from checked raw complement')
                    pairs[b]+=2**13
    frozen={r['sb_outer']:int(r['words']) for r in records(DATA/'dispatch-partition.csv') if r['dm_outer']=='dm.949'}
    if pairs!=frozen or pairs['outside']!=6201344 or sum(pairs.values())!=8650752:
        raise ValueError('incomplete original SIMD structure outside pair')
    return dict(pairs)


def receipt(spec):
    native=json.loads((HERE/NATIVE).read_text())
    if native['kernels']!=['lean','hol'] or any(native['revisions'][k]!=spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect structure-memory source kernels or pins')
    cert=HERE/CERT
    if (cert.read_bytes()!=(HERE/HOL).read_bytes() or native['structure_outside_formulas_sha256']!=digest(cert)
            or [x.split()[0] for x in cert.read_text().splitlines()]!=ROOTS):
        raise ValueError('original structure-memory outside proof objects changed')
    files=[NATIVE,LEAN,HOL,CERT,'OriginalClosure/StructureOutsideAudit.lean']+['hol_bridge/'+f for f in
        ['StructureDecode.lean','StructureAction.lean','StructureOutside.ml','RegisterOutside.ml','StructureOutsideTokens.lean',
         'StructureOutsideTerms.lean','StructureOutsideComparison.lean','StructureOutsideCounts.lean','StatePorts.lean',
         'RegMemoryDispatch.lean','PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py']]
    pairs=partition()
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'raw_words':sum(pairs.values()),
        'pair_words':pairs,'native_roots':ROOTS,'sha256':{f:digest(HERE/f) for f in files},
        'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.StructureOutsideAudit.log').read_bytes()!=(HERE/LEAN).read_bytes()
            or (out/'original-kernels/structure-outside-formulas.cert').read_bytes()!=(HERE/HOL).read_bytes()):
        raise ValueError('exact original AdvSIMD structure complement evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_UNSUPPORTED' or row['evidence']!=RECORD:
        raise ValueError('incorrect complete AdvSIMD structure outside row')
    if receipt(spec)!=json.loads((HERE/RECORD).read_text()):
        raise ValueError('structure-memory outside receipt mismatch')

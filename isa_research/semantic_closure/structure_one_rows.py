"""Audit all four single-vector LD1/ST1 structure-memory selectors."""
import json
from pathlib import Path

from memory_partition_rows import digest
from writeback_rows import shared_cubes

HERE=Path(__file__).resolve().parent
ROWS={548:(0xffa0f000,0x0c807000),553:(0xffbff000,0x0c007000),
      558:(0xffa0f000,0x4c807000),563:(0xffbff000,0x4c007000)}
KEYS={f'G6.pair.dm.949.sb.{k}' for k in ROWS}|{f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD='evidence/structure-one.json'
LEAN='evidence/structure-one-lean.txt'
HOL='evidence/native-structure-one.txt'
NATIVE='hol_bridge/replay-85dbc00d.json'
CERT='hol_bridge/structure-one-formulas.cert'
ROOTS=['v1'+w+b+p for w in ['D','Q'] for b in ['store','load'] for p in ['Base','Post']]


def receipt(spec):
    native=json.loads((HERE/NATIVE).read_text())
    if native['kernels']!=['lean','hol'] or any(native['revisions'][k]!=spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original vector-memory source kernels or pins')
    cert=HERE/CERT
    if (native['structure_one_formulas_sha256']!=digest(cert) or cert.read_bytes()!=(HERE/HOL).read_bytes()
            or [line.split()[0] for line in cert.read_text().splitlines()]!=ROOTS):
        raise ValueError('original SIMD single-register roots changed')
    files=[NATIVE,LEAN,HOL,CERT,'OriginalClosure/StructureOneAudit.lean']+['hol_bridge/'+f for f in
        ['StructureDecode.lean','StructureAction.lean','StructureGraph.lean','StructureOutsideCounts.lean','StructureOne.ml',
         'StructureOneTokens.lean','StructureOneTerms.lean','StructureOneTransfer.lean','StructureOneAction.lean',
         'StructureOneComparison.lean','WideByteMap.lean','PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py',
         'StatePorts.lean','WritebackAction.lean','MemoryPermissions.lean','WordBus.lean']]
    sizes=shared_cubes('dm.949',ROWS)
    if sum(sizes.values())!=540672:
        raise ValueError('single-register SIMD structure word count changed')
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'raw_words':sum(sizes.values()),
            'pair_words':sizes,'post_words':524288,'bare_words':16384,'native_roots':ROOTS,
            'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.StructureOneAudit.log').read_bytes()!=(HERE/LEAN).read_bytes()
            or (out/'original-kernels/structure-one-formulas.cert').read_bytes()!=(HERE/HOL).read_bytes()):
        raise ValueError('exact original SIMD single-register proof evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_DISCREPANCY' or row['evidence']!=RECORD:
        raise ValueError('incorrect original SIMD single-register obligation')
    if receipt(spec)!=json.loads((HERE/RECORD).read_text()):
        raise ValueError('SIMD single-register receipt mismatch')

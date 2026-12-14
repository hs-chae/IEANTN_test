"""Audit all four multi-vector contiguous LD1/ST1 structure-memory selectors."""
import json
from pathlib import Path

from memory_partition_rows import digest
from writeback_rows import shared_cubes

HERE=Path(__file__).resolve().parent
ROWS={569:(0xffa0f000,0x4c80a000),
      574:(0xffbff000,0x4c00a000),
      584:(0xffa0f000,0x4c802000),
      589:(0xffbff000,0x4c002000),
      594:(0xffa0f000,0x0c802000),
      599:(0xffbff000,0x0c002000),
      606:(0xffa0f000,0x4c806000),
      611:(0xffbff000,0x4c006000),
      614:(0xffa0f000,0x0c806000),
      619:(0xffbff000,0x0c006000)}
KEYS={f'G6.pair.dm.949.sb.{k}' for k in ROWS}|{f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD='evidence/structure-many.json'
LEAN='evidence/structure-many-lean.txt'
HOL='evidence/native-structure-many.txt'
NATIVE='hol_bridge/replay-3242b47f.json'
CERT='hol_bridge/structure-many-formulas.cert'
ROOTS=['v'+w+b+p for w in ['2Q','3D','3Q','4D','4Q'] for b in ['store','load'] for p in ['Base','Post']]


def receipt(spec):
    native=json.loads((HERE/NATIVE).read_text())
    if native['kernels']!=['lean','hol'] or any(native['revisions'][k]!=spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original vector-memory source kernels or pins')
    cert=HERE/CERT
    if (native['structure_many_formulas_sha256']!=digest(cert) or cert.read_bytes()!=(HERE/HOL).read_bytes()
            or [line.split()[0] for line in cert.read_text().splitlines()]!=ROOTS):
        raise ValueError('original SIMD multi-register roots changed')
    files=[NATIVE,LEAN,HOL,CERT,'OriginalClosure/StructureManyAudit.lean']+['hol_bridge/'+f for f in
        ['StructureDecode.lean','StructureAction.lean','StructureGraph.lean','StructureOutsideCounts.lean','StructureMany.ml',
         'StructureManyTokens.lean','StructureManyTerms.lean','StructureManyTransfer.lean','StructureManyAction.lean',
         'StructureManyComparison.lean','StructureManyLayout.lean','StructureOneAction.lean','StructureOneTransfer.lean',
         'StructureOne.ml','WideByteMap.lean','PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py',
         'StatePorts.lean','WritebackAction.lean','MemoryPermissions.lean','WordBus.lean']]
    sizes=shared_cubes('dm.949',ROWS)
    if sum(sizes.values())!=1351680:
        raise ValueError('multi-register SIMD structure word count changed')
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'raw_words':sum(sizes.values()),
            'pair_words':sizes,'post_words':1310720,'bare_words':40960,'native_roots':ROOTS,
            'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.StructureManyAudit.log').read_bytes()!=(HERE/LEAN).read_bytes()
            or (out/'original-kernels/structure-many-formulas.cert').read_bytes()!=(HERE/HOL).read_bytes()):
        raise ValueError('exact original SIMD multi-register proof evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_DISCREPANCY' or row['evidence']!=RECORD:
        raise ValueError('incorrect original SIMD multi-register obligation')
    if receipt(spec)!=json.loads((HERE/RECORD).read_text()):
        raise ValueError('SIMD multi-register receipt mismatch')

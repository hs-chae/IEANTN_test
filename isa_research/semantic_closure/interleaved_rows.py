"""Audit all five original shared interleaved vector-memory selectors."""
import json
from pathlib import Path

from memory_partition_rows import digest
from writeback_rows import shared_cubes

HERE=Path(__file__).resolve().parent
ROWS={624:(0xffbff000,0x0c9f8000),630:(0xffbff000,0x4c9f8000),636:(0xffbff000,0x0c008000),
      642:(0xffbff000,0x4c008000),667:(0xbfa0f000,0x0c804000)}
KEYS={f'G6.pair.dm.949.sb.{k}' for k in ROWS}|{f'G6.sb.{k}.{m:08x}.{v:08x}' for k,(m,v) in ROWS.items()}
RECORD='evidence/interleaved.json'
LEAN='evidence/interleaved-lean.txt'
HOL='evidence/native-interleaved.txt'
NATIVE='hol_bridge/replay-af39371e.json'
CERT='hol_bridge/interleaved-formulas.cert'
ROOTS=['il'+sh+str(z)+ld for sh in ['2DBase','2DPost','2QBase','2QPost','3DPost','3QPost']
       for z in range(4) for ld in ['Store','Load']]


def receipt(spec):
    native=json.loads((HERE/NATIVE).read_text())
    if native['kernels']!=['lean','hol'] or any(native['revisions'][k]!=spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original vector-memory source kernels or pins')
    cert=HERE/CERT
    if (native['interleaved_formulas_sha256']!=digest(cert) or cert.read_bytes()!=(HERE/HOL).read_bytes()
            or [line.split()[0] for line in cert.read_text().splitlines()]!=ROOTS):
        raise ValueError('original SIMD interleaved roots changed')
    files=[NATIVE,LEAN,HOL,CERT,'OriginalClosure/InterleavedAudit.lean']+['hol_bridge/'+f for f in
        ['StructureDecode.lean','StructureAction.lean','StructureGraph.lean','StructureOutsideCounts.lean',
         'InterleavedMemory.ml','StructureShuffle.ml','InterleavedTokens.lean','InterleavedTerms.lean',
         'InterleavedTransfer.lean','InterleavedLayout.lean','InterleavedStore.lean','InterleavedAction.lean',
         'InterleavedProjection.lean','InterleavedFetched.lean','InterleavedComparison.lean','ShuffleLane.lean',
         'StructureMany.ml','StructureManyLayout.lean','StructureOne.ml','StructureOneTransfer.lean','WideByteMap.lean',
         'PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py','StatePorts.lean','MemoryPermissions.lean']]
    sizes=shared_cubes('dm.949',ROWS)
    if sum(sizes.values())!=557056:
        raise ValueError('interleaved SIMD structure word count changed')
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'raw_words':sum(sizes.values()),
            'pair_words':sizes,'positive_words':487424,'both_unsupported_words':69632,'native_roots':ROOTS,
            'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.InterleavedAudit.log').read_bytes()!=(HERE/LEAN).read_bytes()
            or (out/'original-kernels/interleaved-formulas.cert').read_bytes()!=(HERE/HOL).read_bytes()):
        raise ValueError('exact original SIMD interleaved proof evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_DISCREPANCY' or row['evidence']!=RECORD:
        raise ValueError('incorrect original SIMD interleaved obligation')
    if receipt(spec)!=json.loads((HERE/RECORD).read_text()):
        raise ValueError('SIMD interleaved receipt mismatch')

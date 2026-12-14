"""Check the two complete original DM949 masks against all 20 first-match pairs."""
from collections import Counter
import json
from pathlib import Path

from memory_partition_rows import digest
import interleaved_rows
import structure_many_rows
import structure_one_rows
import structure_outside_rows

HERE=Path(__file__).resolve().parent
KEYS={'G6.dm.949.bfbf0000.0c000000','G6.dm.949.bfa00000.0c800000'}
RECORD='evidence/structure-partition.json'
NATIVE='hol_bridge/replay-fb4669bf.json'
LEAN='evidence/structure-partition-lean.txt'
HOL='evidence/native-structure-partition.txt'
PARTS=[structure_outside_rows,structure_one_rows,structure_many_rows,interleaved_rows]
CERTS={Path(m.CERT).name:(stem+'_formulas_sha256',m.ROOTS) for m,stem in zip(PARTS,
       ['structure_outside','structure_one','structure_many','interleaved'])}


def native_text(directory):
    lines=[]
    for f,(_,roots) in CERTS.items():
        data=(directory/f).read_text().splitlines()
        if [x.split()[0] for x in data]!=roots:
            raise ValueError('changed original AdvSIMD proposition list '+f)
        lines.extend(data)
    if len(lines)!=88:
        raise ValueError('incomplete original structure roots')
    return '\n'.join(lines)+'\n'


def partition():
    pairs=structure_outside_rows.partition()
    shared={**structure_one_rows.ROWS,**structure_many_rows.ROWS,**interleaved_rows.ROWS}
    split={}
    for tag,mask,val in [('bare',0xbfbf0000,0x0c000000),('post',0xbfa00000,0x0c800000)]:
        inside={f'sb.{k}':2**(32-(mask|s).bit_count()) for k,(s,v) in shared.items() if not (v^val)&s&mask}
        inside['outside']=2**(32-mask.bit_count())-sum(inside.values())
        split[tag]=inside
    if (Counter(split['bare'])+Counter(split['post'])!=pairs or sum(split['bare'].values())!=262144
            or sum(split['post'].values())!=8388608 or len(shared)!=19):
        raise ValueError('original SIMD structure outer-mask census mismatch')
    return split


def receipt(spec):
    native=json.loads((HERE/NATIVE).read_text())
    if native['kernels']!=['lean','hol'] or any(native['revisions'][k]!=spec['original_revisions'][v]
            for k,v in [('dm','arm64_semantics'),('sb','s2n_bignum'),('hol','hol_light')]):
        raise ValueError('incorrect original structure-memory source pins')
    if any(native[field]!=digest(HERE/'hol_bridge'/f) for f,(field,_) in CERTS.items()):
        raise ValueError('changed original structure native proposition')
    if (HERE/HOL).read_text()!=native_text(HERE/'hol_bridge'):
        raise ValueError('incomplete normalized original structure proof transcript')
    files=[NATIVE,HOL,LEAN,'OriginalClosure/StructurePartitionAudit.lean']+['hol_bridge/'+f for f in CERTS]+[
        'hol_bridge/'+f for f in ['StructurePartition.lean','StructureOutsideCounts.lean','StructureOneComparison.lean',
          'StructureManyComparison.lean','InterleavedComparison.lean','StructureDecode.lean','StructureAction.lean','StructureGraph.lean']]
    return {'obligations':sorted(KEYS),'original_revisions':spec['original_revisions'],'raw_words':8650752,
        'pair_words_by_mask':partition(),'native_root_count':88,
        'partition':{'native_outside':6201344,'one_vector':540672,'many_vectors':1351680,
                     'interleaved':487424,'interleaved_reserved':69632},
        'sha256':{f:digest(HERE/f) for f in files},'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    if ((out/'OriginalClosure.StructurePartitionAudit.log').read_bytes()!=(HERE/LEAN).read_bytes()
            or native_text(out/'original-kernels')!=(HERE/HOL).read_text()):
        raise ValueError('complete original structure-memory kernel evidence changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status']!='PROVED_DISCREPANCY' or row['evidence']!=RECORD:
        raise ValueError('wrong original SIMD outer-mask entry')
    if receipt(spec)!=json.loads((HERE/RECORD).read_text()):
        raise ValueError('SIMD structure outer-mask receipt mismatch')

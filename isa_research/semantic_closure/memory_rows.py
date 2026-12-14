"""Verify a three-model physical store and the complete unsigned-immediate W/X selector."""
import json
from pathlib import Path

import hint_row
import shared_rows

HERE = Path(__file__).resolve().parent
SITE = 'G5.site.0x400088'
PAIR = 'G6.pair.dm.668.sb.336'
OUTER = 'G6.sb.336.bf800000.b9000000'
KEYS = (SITE, PAIR, OUTER)
RECORD = {'site': 'evidence/physical-store-site.json', 'immediate': 'evidence/immediate-memory.json'}
NATIVE = 'hol_bridge/replay-f3d98349.json'


def receipt(spec, site):
    native = json.loads((HERE/NATIVE).read_text())
    revisions = {'dm':'arm64_semantics', 'sb':'s2n_bignum', 'hol':'hol_light'}
    if native['kernels'] != ['lean', 'hol'] or any(
        native['revisions'][key] != spec['original_revisions'][name] for key,name in revisions.items()
    ):
        raise ValueError('physical memory source revisions differ from the frozen originals')
    if site:
        matches = [r for r in hint_row.records(HERE.parent/'fresh/audit/words.csv')
                   if r['virtual_address'] == '0x400088']
        if matches != [dict(virtual_address='0x400088', elf_word='0xf820788b',
                            xml_basename='str_reg_gen', normalized_instruction='.strReg 11 4 0 true')]:
            raise ValueError('the site no longer denotes the proved fetched store')
        claims = {SITE: matches[0]}
        sources = ['LCMClosure/'+f+'.lean' for f in
                   ('PhysicalStoreSite','PhysicalStoreConsumer','PhysicalStoreAudit','StateRelation',
                    'Permissions','RawStep','WriteHistory','ThreeStores')]
        proof = ['FetchedMemory.ml','FetchedMemory.lean','MemorySimulation.lean',
                 'MemoryFormulaTerms.lean','MemoryFormulaTokens.lean','MemoryFormulaTransfer.lean']
        cert, field = 'memory-formulas.cert', 'memory_formulas_sha256'
        export = 'evidence/physical-store-lean.txt'
        roots = ['siteStr']
    else:
        mask, value = 0xbf800000, 0xb9000000
        for side, selector in [('dm', 'dm.668'), ('sb', 'sb.336')]:
            shared_rows.check_selector(side, selector, mask, value)
        actual = [(r['dm_outer'],int(r['words'])) for r in hint_row.records(hint_row.DATA/'dispatch-partition.csv')
                  if r['sb_outer']=='sb.336']
        row, = [r for r in hint_row.records(hint_row.DATA/'sb-patterns.csv') if r['id']=='sb.336']
        size = 1 << (32-mask.bit_count())
        if actual != [('dm.668',size)] or (int(row['mask'],16),int(row['value'],16)) != (mask,value):
            raise ValueError('the overlapping pair or the complete original SB selector changed')
        claims = {k: {'mask':hex(mask), 'value':hex(value), 'words':size} for k in (PAIR,OUTER)}
        sources = ['OriginalClosure/ImmediateMemoryAudit.lean']
        proof = ['ImmMemory.ml','ImmMemoryDecode.lean','ImmMemoryAction.lean','ImmMemoryFormulaTokens.lean',
                 'ImmMemoryFormulaTerms.lean','ImmMemoryFormulaTransfer.lean','ImmMemoryComparison.lean',
                 'RegMemoryDispatch.lean','RegMemoryDataTrace.lean','RowSimulation.lean','Word32Bus.lean']
        cert, field = 'imm-memory-formulas.cert', 'immediate_memory_formulas_sha256'
        export = 'evidence/immediate-memory-lean.txt'
        roots = ['immXstr','immXldr','immWstr','immWldr']
    certificate = HERE/'hol_bridge'/cert
    names = [line.split()[0] for line in certificate.read_text().splitlines()]
    if native[field] != hint_row.digest(certificate) or any(names.count(name)!=1 for name in roots):
        raise ValueError('the native whole-formula replay and typed certificate differ')
    common = ['PhysicalLanguage.lean','PhysicalFormula.ml','physical_emit.py','StatePorts.ml','StatePorts.lean',
              'EventPorts.ml','EventPorts.lean','WordBus.lean','MemoryPermissions.lean']
    sources += [NATIVE, export] + ['hol_bridge/'+f for f in [cert]+common+proof]
    return {'obligations':claims, 'native_roots':roots, 'original_revisions':spec['original_revisions'],
            'sha256':{f:hint_row.digest(HERE/f) for f in sources},
            'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def validate(spec,row):
    site = row['id'] == SITE
    path = RECORD['site' if site else 'immediate']
    if row['status']!='PROVED_DISCREPANCY' or row['evidence']!=path:
        raise ValueError('incorrect physical memory evidence at '+row['id'])
    if receipt(spec,site)!=json.loads((HERE/path).read_text()):
        raise ValueError('whole memory proof, physical word or native receipt changed at '+row['id'])

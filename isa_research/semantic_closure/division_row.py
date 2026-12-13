"""Check the complete one-sided DM data-processing cell against both outer dispatches."""
import json
from pathlib import Path

import hint_row
from shared_rows import COMMON, check_selector

HERE = Path(__file__).resolve().parent
KEY = 'G6.pair.dm.517.outside'
RECORD = 'evidence/division-row.json'
EXPORTS = ['native-division-row.txt', 'division-row-lean.txt']


def receipt(spec):
    mask = 0x7fe0fc00
    controls = [n for n in range(64) if n < 8 or 12 <= n < 16 or n >= 24]
    sb = [(int(r['mask'],16), int(r['value'],16)) for r in hint_row.records(hint_row.DATA/'sb-patterns.csv')]
    for op in controls:
        value = 0x1ac00000 | (op << 10)
        check_selector('dm', 'dm.517', mask, value)
        if any(((value ^ other) & (mask & bits)) == 0 for bits, other in sb):
            raise ValueError('original SB pattern intersects division/Outside')
    counts = [int(r['words']) for r in hint_row.records(hint_row.DATA/'dispatch-partition.csv')
              if (r['dm_outer'], r['sb_outer']) == ('dm.517','outside')]
    per_control = 1 << (32 - mask.bit_count())
    if counts != [len(controls)*per_control] or counts != [3407872]:
        raise ValueError('outside family no longer exhausts the exact frozen complement')
    files = ['hol_bridge/'+f for f in COMMON + ['Division.ml','Division.lean','FamilyAction.lean',
             'FamilyDecode.lean','FetchedMemory.lean','Branches.lean']]
    files += ['OriginalClosure/DivisionAudit.lean'] + ['evidence/'+f for f in EXPORTS]
    return dict(id=KEY, original_revisions=spec['original_revisions'], status='PROVED_UNSUPPORTED',
                unsupported='original s2n', mask=hex(mask), controls=controls, raw_words=counts[0],
                division_words=2*per_control, reserved_words=(len(controls)-2)*per_control,
                original_hol_roots=['CLOSURE_DP_OUTSIDE_NONE','CLOSURE_DIV_PHYSICAL_STUCK','CLOSURE_DP_OUTSIDE_TOTAL'],
                sha256={f:hint_row.digest(HERE/f) for f in files},
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    if row['status'] != 'PROVED_UNSUPPORTED' or row['evidence'] != RECORD or receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('division and reserved cell evidence or raw domain changed')

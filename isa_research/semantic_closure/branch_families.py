"""Check the original outer selector of each branch, conditional compare and select."""
import json
from pathlib import Path

import hint_row
import shared_rows

HERE = Path(__file__).resolve().parent
GROUPS = {363: (254,), 373: (258,), 381: (262,), 393: (256,), 465: (271,274), 478: (267,)}
FILE = 'evidence/branch-families.json'


def selectors():
    tables = {}
    for side in ('dm','sb'):
        tables[side] = {r['id']:r for r in hint_row.records(hint_row.DATA/(side+'-patterns.csv'))}
    result = {}
    for dm, arms in GROUPS.items():
        cells = [f'G6.pair.dm.{dm}.sb.{sb}' for sb in arms]
        def insert(key, parts):
            side = key.split('.')[0]
            row = tables[side][key]
            result['.'.join(('G6', key, row['mask'], row['value']))] = (key,row,parts)
        insert(f'dm.{dm}',cells)
        for sb, cell in zip(arms,cells,strict=True):
            insert(f'sb.{sb}',[cell])
    return result


KEYS = set(selectors())


def receipt(spec):
    census = hint_row.records(hint_row.DATA/'dispatch-partition.csv')
    claims = {}
    for obligation, (selector,row,cells) in selectors().items():
        side = selector.split('.')[0]
        mask, value = (int(row[k],16) for k in ('mask','value'))
        shared_rows.check_selector(side,selector,mask,value)
        actual = {f"G6.pair.{r['dm_outer']}.{r['sb_outer']}":int(r['words'])
                  for r in census if r[side+'_outer']==selector}
        if set(actual)!=set(cells) or sum(actual.values())!=1<<(32-mask.bit_count()):
            raise ValueError('selector has a missing or split original cell: '+selector)
        children = {}
        for cell in cells:
            name, m, v, count, *_ = shared_rows.CLAIMS[cell]
            path = HERE/'evidence'/(name+'.json')
            if (m & mask)!=mask or (v & mask)!=value or count!=actual[cell]:
                raise ValueError('child cube does not cover the stated selector')
            if shared_rows.receipt(cell,spec)!=json.loads(path.read_text()):
                raise ValueError('child semantic proof fingerprint does not match')
            children[cell] = hint_row.digest(path)
        claims[obligation] = {'words':sum(actual.values()), 'children':children}
    files = ['OriginalClosure/BranchFamilies.lean','OriginalClosure/BranchFamiliesAudit.lean',
             'evidence/branch-families-lean.txt']
    return {'original_revisions':spec['original_revisions'],'selectors':claims,
            'sha256':{f:hint_row.digest(HERE/f) for f in files},
            'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def validate(spec,row):
    if row['status']!='PROVED_DISCREPANCY' or row['evidence']!=FILE:
        raise ValueError('unexpected outer branch/select evidence at '+row['id'])
    if receipt(spec)!=json.loads((HERE/FILE).read_text()):
        raise ValueError('branch/select source or coverage changed at '+row['id'])

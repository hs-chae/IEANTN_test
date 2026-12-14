"""Bind the native multiply parent, original decoder arms and their actions to identical physical domains."""
import hashlib
import json
from pathlib import Path

import hint_row
import shared_rows

HERE = Path(__file__).resolve().parent
PARENT = 'G6.dm.533.7f000000.1b000000'
OUTSIDE = 'G6.pair.dm.533.outside'
REGISTRATION = {
    310: (20,'7fe00000','1b000000',{'arm_MADD':(0,2),'arm_MSUB':(1,3)}),
    321: (23,'ffe0fc00','9b407c00',{'arm_SMULH':(5,)}),
    323: (24,'ffe0fc00','9bc07c00',{'arm_UMULH':(4,)}),
    325: (25,'ffe00000','9ba00000',{'arm_UMADDL':(6,),'arm_UMSUBL':(7,)})}
KEYS = {PARENT, OUTSIDE}
for line, (arm,mask,value,actions) in REGISTRATION.items():
    KEYS.add(f'G6.sb.{line}.{mask}.{value}')
    KEYS.update(f'G6.action.{arm}.{name}' for name in actions)
FILE = 'evidence/multiply-parent.json'


def partitions():
    # All 1024 disjoint raw control cubes are independent of Rn, Rm and Rd.
    masks = [(row['id'], int(row['mask'],16), int(row['value'],16))
             for row in hint_row.records(hint_row.DATA/'sb-patterns.csv')]
    shared_rows.check_selector('dm','dm.533',0x7f000000,0x1b000000)
    counts = {}
    one_sided = 0
    for sf in range(2):
        for op in range(8):
            for sub in range(2):
                for acc in range(32):
                    mask = 0xffe0fc00
                    value = sf<<31 | 0x1b000000 | op<<21 | sub<<15 | acc<<10
                    matches = [(key,m) for key,m,v in masks if ((v^value) & mask & m)==0]
                    if len(matches)>1 or any((m & mask)!=m for _,m in matches):
                        raise ValueError('SB decoder rows split a claimed control cube')
                    key = matches[0][0] if matches else 'outside'
                    counts[key] = counts.get(key,0) + (1<<15)
                    if not matches and sf==1 and op==1:
                        one_sided += 1<<15
    cells = {r['sb_outer']:int(r['words']) for r in hint_row.records(hint_row.DATA/'dispatch-partition.csv')
             if r['dm_outer']=='dm.533'}
    if counts!=cells or sum(counts.values())!=1<<25 or one_sided!=2097152:
        raise ValueError('original multiply physical domain changed')
    return counts, one_sided


def receipt(spec):
    counts, signed = partitions()
    lines = (HERE/'evidence/native-multiply-actions.txt').read_text().split('forall ')[1:]
    if len(lines)!=8:
        raise ValueError('missing original multiply opcode conclusions')
    arms = {r['arm']:r for r in json.loads((HERE.parent/'hol/action_witnesses.json').read_text())}
    actions = {}
    for line,(arm,mask,value,expected) in REGISTRATION.items():
        row=arms[arm]
        if row['first_line']!=line or set(row['witness_by_action'])!=set(expected):
            raise ValueError('original action inventory changed')
        for name,positions in expected.items():
            terms = [lines[i] for i in positions]
            if any('SOME ('+name+' ' not in term for term in terms):
                raise ValueError('native decoder exposes another source action')
            actions[f'G6.action.{arm}.{name}'] = [hashlib.sha256(x.encode()).hexdigest() for x in terms]
    sources = ['OriginalClosure/'+n for n in ['MultiplyOutside.ml','MultiplyOutside.lean','MultiplyPartition.lean',
               'MultiplyAudit.lean','MultiplyParentAudit.lean']]
    sources += ['hol_bridge/'+f for f in shared_rows.COMMON+[
        'Multiply.ml','MultiplyMath.lean','MultiplyAction.lean','MultiplyDecode.lean','MultiplySimulation.lean',
        'PhysicalLanguage.lean','PhysicalFormula.ml','MultiplyFormulaTransfer.lean','MultiplyFormulaTerms.lean',
        'MultiplyFormulaTokens.lean','multiply-formulas.cert','FamilyMemory.ml','Branches.ml','Division.lean']]
    sources += ['evidence/'+f for f in ['multiply-parent-lean.txt','native-multiply-outside.txt','native-multiply-actions.txt']]
    child = {name:hint_row.digest(HERE/f'evidence/{shared_rows.CLAIMS[name][0]}.json')
             for name in shared_rows.CLAIMS if name.startswith('G6.pair.dm.533.')}
    return dict(original_revisions=spec['original_revisions'], claims=sorted(KEYS), original_decoder_actions=actions,
                raw_words=sum(counts.values()), cells=counts, signed_widening_linux_only=signed,
                neither_decoder=counts['outside']-signed, checked_children=child,
                native_rejections=['CLOSURE_MUL_OUTSIDE_NONE','CLOSURE_MUL_OUTSIDE_TOTAL'],
                domain='All SF/op/sub/Ra/Rm/Rn/Rd values and source states, all successor sets on shared architectural coordinates, with native and DIT-dependent trace observations tracked separately.',
                sha256={f:hint_row.digest(HERE/f) for f in sources},replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    status = 'PROVED_UNSUPPORTED' if row['id']==OUTSIDE else 'PROVED_DISCREPANCY'
    if row['evidence']!=FILE or row['status']!=status or receipt(spec)!=json.loads((HERE/FILE).read_text()):
        raise ValueError('original multiply coverage or evidence mismatch at '+row['id'])

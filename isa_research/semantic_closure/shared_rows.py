"""Bind two original raw cubes, both native successor laws, and retained kernel exports."""
import json
from pathlib import Path

import hint_row

HERE = Path(__file__).resolve().parent
MEM = 'G6.pair.dm.679.sb.339'
BRANCH = 'G6.pair.dm.363.sb.254'
CLAIMS = {
    'G6.pair.dm.517.sb.294': ('shift-row', 0x7fe0f000, 0x1ac02000, 262144, [
        'Division.lean','VariableShift.ml','ShiftBits.lean','ShiftAction.lean','ShiftSimulation.lean',
        'BranchSimulation.lean','FamilyDecode.lean','FamilyAction.lean'],
        ['CLOSURE_'+w+op+'_TOTAL' for w in ('W','X') for op in ('LSLV','LSRV','ASRV','RORV')],
        'ShiftAudit', 'All W and X LSLV/LSRV/ASRV/RORV words, all shift amounts, destination and source registers. Full bit graph, fetch permission, status and alignment complements. Both successor directions and DIT-dependent source events.'),
    'G6.pair.dm.478.sb.267': ('select-row', 0x3fe00800, 0x1a800000, 4194304, [
        'Select.ml','SelectDecode.lean','SelectAction.lean','SelectSimulation.lean','CondFlags.lean','CondFlags.ml',
        'FamilyDecode.lean','FamilyAction.lean'],
        ['CLOSURE_'+w+op+'_TOTAL' for w in ('W','X') for op in ('CSEL','CSINC','CSINV','CSNEG')],
        'SelectAudit','All conditional selects, increments, inversions and negations at both widths. All condition, register, flag, fetch and status values, full architectural frame and DIT-dependent operand effects.'),
    MEM: ('memory-row', 0xbfa0ec00, 0xb8206800, 262144, [
        'FamilyDecode.lean','FamilyMemory.ml','Word32Memory.ml','Word32Bus.lean',
        'MemoryPermissions.lean','MemorySimulation.lean','FamilyAction.lean',
        'FamilySimulation.lean','RowAction.lean','RowSimulation.lean'],
        ['CLOSURE_FAMILY_'+k+'_TOTAL' for k in ('STR0','STR3','LDR0','LDR3','WSTR0','WSTR2','WLDR0','WLDR2')],
        'MemoryRow', 'All W32/X64 UXTX register-offset LDR/STR words. Independent raw register, index, scale, width and direction fields. Full native nondeterministic SP-failure set and all original DeepMind fetch/status/permission cases. Exact common-state and access projection on the matched domain, with differing full traces.'),
    BRANCH: ('branch-row', 0x7c000000, 0x14000000, 134217728, [
        'Branches.lean','Branches.ml','BranchSimulation.lean','BranchSimulation.ml','Ripple.ml'],
        ['CLOSURE_B_TOTAL','CLOSURE_BL_TOTAL'], 'BranchAudit',
        'Immediate B/BL across both values of link and all signed displacements. Necessary and sufficient common-architecture agreement, including empty/nonrunning and denied-fetch self-loop cases. HOL keeps the exact jump target in history and DeepMind emits the source PC.')}
for sid, operand, value in [('271','reg',0x3a400000),('274','imm',0x3a400800)]:
    CLAIMS['G6.pair.dm.465.sb.'+sid] = ('conditional-'+operand, 0x3fe00c10, value, 1048576,
        ['CondDecode.lean','CondFlags.lean','CondAction.lean','CondSimulation.lean','CondCompare.ml',
         'CondFlags.ml','FamilyDecode.lean','FamilyAction.lean'],
        ['CLOSURE_'+w+op+'_'+operand.upper() for w in ('W','X') for op in ('CCMN','CCMP')],
        'ConditionalAudit','Conditional compare with '+operand+' operand. All widths, actions, register and operand fields, four-bit condition and fallback NZCV. Both directions and all fetch, status and trace complements.')

for dm, sb, name, mask, value, count, instructions, domain in [
    (393, 256, 'bcond', 0xff000010, 0x54000000, 8388608, ['BCOND'],
     'B.cond across all conditions and signed 19-bit fields.'),
    (373, 258, 'comparebranch', 0x7e000000, 0x34000000, 67108864,
     ['WCBZ','WCBNZ','XCBZ','XCBNZ'], 'Compare branches across W/X, zero/nonzero, all registers and 19-bit offsets.'),
    (381, 262, 'testbranch', 0x7e000000, 0x36000000, 67108864,
     ['WTBZ','WTBNZ','XTBZ','XTBNZ'], 'Test branches across zero/nonzero, every bit of all registers and 14-bit offsets.')]:
    CLAIMS[f'G6.pair.dm.{dm}.sb.{sb}'] = (
        name, mask, value, count,
        ['ConditionalBranches.ml','TestBranchDecode.lean','TestBranchAction.lean','TestBranchSimulation.lean',
         'CondFlags.ml','CondFlags.lean','FamilyDecode.lean','FamilyAction.lean','Branches.ml','BranchSimulation.lean'],
        ['CLOSURE_'+op+'_TOTAL' for op in instructions], 'TestBranchAudit',
        domain+' Exact raw inverse, all successor sets including denied fetch, nonrunning and unaligned states; original frame, taken bit, DIT and trace effects.')

for sb, name, mask, value, count, instructions, domain in [
    (310, 'macc', 0x7fe00000, 0x1b000000, 4194304, ['WMADD','WMSUB','XMADD','XMSUB'], '32/64-bit multiply-add and multiply-subtract'),
    (325, 'umaccl', 0xffe00000, 0x9ba00000, 2097152, ['UMADDL','UMSUBL'], 'Widening unsigned multiply-accumulate'),
    (323, 'umulh', 0xffe0fc00, 0x9bc07c00, 32768, ['UMULH'], 'Unsigned high half of full 128-bit product'),
    (321, 'smulh', 0xffe0fc00, 0x9b407c00, 32768, ['SMULH'], 'Signed high half of full 128-bit product')]:
    CLAIMS[f'G6.pair.dm.533.sb.{sb}'] = (
        name, mask, value, count,
        ['Multiply.ml','MultiplyDecode.lean','MultiplyMath.lean','MultiplyAction.lean','MultiplySimulation.lean',
         'PhysicalFormula.ml','PhysicalLanguage.lean','MultiplyFormulaTransfer.lean','MultiplyFormulaTerms.lean',
         'MultiplyFormulaTokens.lean','multiply-formulas.cert',
         'FamilyDecode.lean','FamilyAction.lean','BranchSimulation.lean'],
        ['CLOSURE_'+op+'_TOTAL' for op in instructions], 'MultiplyAudit',
        domain+'. Independent physical-word, signed/unsigned integer and two-sided all-state successor laws including full architectural frames, fetch failures and DIT observations.')

COMMON = ['StatePorts.lean','StatePorts.ml','BitPorts.ml','BitPorts.lean','Logic.lean','Terms.lean','Tokens.lean',
          'terms.cert','Calculus.lean','Preservation.lean','Export.ml']


def check_selector(name, wanted, mask, value):
    for row in hint_row.records(hint_row.DATA/(name+'-patterns.csv')):
        m, v = (int(row[k],16) for k in ('mask','value'))
        overlaps = ((v ^ value) & (mask & m)) == 0
        if row['id'] == wanted:
            if m & mask == m and overlaps:
                return
            break
        if overlaps:
            raise ValueError('earlier dispatch rule overlaps the claimed whole cube: '+row['id'])
    raise ValueError('raw cube is outside its reported outer rule '+wanted)


def receipt(key, spec):
    name, mask, value, count, files, hol, module, domain = CLAIMS[key]
    _,_,dm,did,sb,sid = key.split('.')
    dm_name, sb_name = dm+'.'+did, sb+'.'+sid
    for table, row in [('dm',dm_name),('sb',sb_name)]:
        check_selector(table,row,mask,value)
    cells = [r for r in hint_row.records(hint_row.DATA/'dispatch-partition.csv')
             if (r['dm_outer'],r['sb_outer']) == (dm_name,sb_name)]
    if len(cells)!=1 or int(cells[0]['words'])!=count or (1 << (32-mask.bit_count()))!=count:
        raise ValueError('frozen cell size and the exact raw mask disagree')
    sources = ['hol_bridge/'+f for f in COMMON+files] + ['OriginalClosure/'+module+'.lean']
    exports = ['evidence/native-'+name+'.txt','evidence/'+name+'-lean.txt']
    return dict(key=key, original_revisions=spec['original_revisions'], status='PROVED_DISCREPANCY',
                mask=hex(mask),value=hex(value),raw_words=count,domain=domain,original_hol_roots=hol,
                sha256={f:hint_row.digest(HERE/f) for f in sources+exports},
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    key=row['id']
    path='evidence/'+CLAIMS[key][0]+'.json'
    if row['status']!='PROVED_DISCREPANCY' or row['evidence']!=path:
        raise ValueError('incorrect native shared-cell evidence at '+key)
    if receipt(key,spec)!=json.loads((HERE/path).read_text()):
        raise ValueError('native shared-cell statement, selector or kernel source changed at '+key)

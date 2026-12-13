"""Check the complete native HINT common cells and the register-branch support gap."""
import json
from collections import Counter
from pathlib import Path

import hint_row

HERE = Path(__file__).resolve().parent
RECORD = 'evidence/original-dispatch.json'
HINT0 = 'G6.pair.dm.251.sb.441'
HINT34 = 'G6.pair.dm.261.sb.445'
REG = 'G6.pair.dm.400.outside'
KINDS = {HINT0: 'PROVED_DISCREPANCY', HINT34: 'PROVED_DISCREPANCY', REG: 'PROVED_UNSUPPORTED'}
BRIDGE = ['BitPorts', 'Bus', 'Coordinates', 'DeepMind', 'HintDomain', 'Hints', 'Logic',
          'Preservation', 'Ripple', 'StatePorts', 'Terms', 'Tokens', 'HintSimulation', 'RegisterBranches']
SOURCES = ['OriginalClosure/OriginalRows.lean', 'OriginalClosure/RegisterComplement.ml',
           'hol_bridge/Calculus.lean', 'hol_bridge/Cell.ml', 'hol_bridge/Native.ml', 'hol_bridge/Export.ml',
           '../hol/families.ml', 'hol_bridge/terms.cert']
SOURCES += ['hol_bridge/'+b+ext for b in BRIDGE for ext in ('.lean', '.ml') if (HERE/'hol_bridge'/(b+ext)).is_file()]
SOURCES += ['hol_bridge/Branches.ml', 'hol_bridge/Branches.lean']


def register_partition():
    patterns = {}
    for original in ('dm', 'sb'):
        patterns[original] = [(r['id'], int(r['mask'], 16), int(r['value'], 16))
                              for r in hint_row.records(hint_row.DATA/f'{original}-patterns.csv')]
    counts = Counter()
    for opcode in range(4):
        for rn in range(32):
            word = 0xd61f0000 + opcode*2097152 + rn*32
            chosen = tuple(next((key for key,mask,value in patterns[m] if word & mask == value), 'outside')
                           for m in ('dm','sb'))
            if chosen != ('dm.400', 'sb.315' if opcode == 2 else 'outside'):
                raise ValueError('wrong original register-branch selector')
            counts[chosen] += 1
    frozen = {(r['dm_outer'],r['sb_outer']):int(r['words'])
              for r in hint_row.records(hint_row.DATA/'dispatch-partition.csv') if r['dm_outer']=='dm.400'}
    if counts != frozen or counts != {('dm.400','outside'):96, ('dm.400','sb.315'):32}:
        raise ValueError('register branch coverage mismatch')
    return {'.'.join(k):v for k,v in sorted(counts.items())}


def current(spec):
    return {
        'original_revisions':spec['original_revisions'],
        'replay':'python3 isa_research/semantic_closure/verify.py --replay',
        'types':KINDS,
        'hint_operands':hint_row.partition(),
        'register_operands':register_partition(),
        'scope':{
            HINT0:'0xd503201f. All successor directions on the common architectural domain. Native s2n history is unchanged. Original DeepMind adds the source PC. Fault/status complements separately classified.',
            HINT34:'0xd503245f. All successor directions on the common architectural domain. Native s2n history is unchanged. Original DeepMind adds the source PC. Fault/status complements separately classified.',
            REG:'All 96 raw words outside RET in this outer cell have no s2n successor. In DeepMind 32 BR and 32 BLR are decoded. The 32 reserved words halt on fetch when running. All status, fetch and event cases have native laws.'},
        'hol_roots':['CLOSURE_HINT_CERTIFICATE','CLOSURE_NOP_TOTAL','CLOSURE_BTI_TOTAL','CLOSURE_REG_UNSUPPORTED','CLOSURE_REG_ABSENT'],
        'lean_roots':['HOLBridge.StatePorts.positive_outcomes','HOLBridge.StatePorts.positive_events',
                      'HOLBridge.StatePorts.executable_coverage','HOLBridge.StatePorts.dmHintTotal',
                      'HOLBridge.StatePorts.laneBytes','OriginalClosure.RegisterComplement.complete',
                      'HOLBridge.DeepMind.regBranchDecode','HOLBridge.DeepMind.regBranchStep','HOLBridge.DeepMind.regBranchTrace'],
        'source_sha256':{f:hint_row.digest(HERE/f) for f in SOURCES},
        'export_sha256':{f:hint_row.digest(HERE/'evidence'/f) for f in ('native-dispatch.txt','original-rows-lean.txt')}
    }


def validate(spec,row):
    if row['status'] != KINDS.get(row['id']) or row['evidence'] != RECORD:
        raise ValueError('wrong claim or receipt for shared HINT and register branch cells')
    if json.loads((HERE/RECORD).read_text()) != current(spec):
        raise ValueError('original structural dispatch proof, evidence or partitions changed')

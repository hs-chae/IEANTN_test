"""Verify the full shared RET register cell at the pinned original revisions."""
import json
from pathlib import Path

import hint_row
import original_rows

HERE = Path(__file__).resolve().parent
KEY = 'G6.pair.dm.400.sb.315'
RECORD = 'evidence/return.json'


def current(spec):
    partition = original_rows.register_partition()
    if partition['dm.400.sb.315'] != 32:
        raise ValueError('wrong native RET cell')
    artifacts = [
        'OriginalClosure/Return.lean', 'OriginalClosure/Return.ml',
        'hol_bridge/Branches.lean', 'hol_bridge/RegisterBranches.lean', 'hol_bridge/RegisterBranches.ml',
        'hol_bridge/StatePorts.lean', 'hol_bridge/StatePorts.ml', 'hol_bridge/HintSimulation.lean',
        'hol_bridge/Ripple.ml', 'hol_bridge/Logic.lean', 'hol_bridge/Terms.lean', 'hol_bridge/terms.cert',
        '../hol/raw_branches.ml', 'evidence/return-lean.txt', 'evidence/native-return.txt']
    return {
        'id': KEY, 'status': 'PROVED_DISCREPANCY', 'original_revisions': spec['original_revisions'],
        'observations': 'On running aligned executable fetch, arbitrary full register, vector, flag, byte-memory and PC states agree both ways, including XZR. HOL prepends EventJump(source,target,true). DeepMind returns source PC and adds the target only when DIT is clear. All fetch-denied, misaligned and non-running successor sets are specified separately.',
        'raw_domain': 'w & 0xfffffc1f = 0xd65f0000', 'original_partition': partition,
        'roots': ['ISA_RET_FRAME', 'CLOSURE_ARM_IMAGE', 'CLOSURE_ARM_READS',
                  *['OriginalClosure.Return.'+n for n in
                    ('raw_cell','readTarget','image','graph_iff','full','outcomes','events','coverage')]],
        'artifacts_sha256': {f: hint_row.digest(HERE/f) for f in artifacts},
        'replay': 'python3 isa_research/semantic_closure/verify.py --replay'}


def validate(spec, row):
    if row['status'] != 'PROVED_DISCREPANCY' or row['evidence'] != RECORD:
        raise ValueError('incorrect RET evidence class')
    if current(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('RET source, kernel terms or native support changed')

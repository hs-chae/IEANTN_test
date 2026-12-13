"""Bind the restricted rounding theorem to actual workload closure and both Arm archives."""
import json
from pathlib import Path
import hint_row

HERE = Path(__file__).resolve().parent
KEY = 'G3.rounding'
RECORD = 'evidence/rounding-row.json'


def receipt(spec):
    fp = HERE/'fp'
    checked = json.loads((fp/'evidence/replay.json').read_text())
    roots = ['SemanticFP.FFTError.scalarPolynomial','SemanticFP.FFTError.vectorPolynomial','SemanticFP.Nu.actual_thresholds']
    data = checked['task_replay']
    if data['proof_value_roots'] != roots or len(data['negative_controls']) < 8 or not all(data['negative_controls'].values()):
        raise ValueError('fixed workload or mutation coverage changed')
    files = list((fp/'SemanticFP').glob('*.lean')) + list((fp/'numerics').rglob('*.lean'))
    files += list(fp.glob('*.py')) + list(fp.glob('*.json')) + [fp/'evidence/replay.json',
             HERE/'OriginalClosure/RoundingAudit.lean', HERE/'evidence/rounding-row-lean.txt']
    return dict(id=KEY, status='PROVED_EQUIVALENCE', original_revisions=spec['original_revisions'],
                domain='FPCR=0; scalar and every active vector lane; signed zeros and admitted normal inputs; exact zero or in-range normal arithmetic results; no divide-by-zero or enabled traps. Comparisons against every finite binary64 competitor. Closure on strict nu, scalar process and separate vector body.',
                archives=[checked['a64_archive_sha256'],checked['sysreg_archive_sha256']], roots=roots,
                sha256={f.relative_to(HERE).as_posix():hint_row.digest(f) for f in sorted(files)},
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    if row['status'] != 'PROVED_EQUIVALENCE' or row['evidence'] != RECORD or receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('FP rounding and workload-closure evidence changed')

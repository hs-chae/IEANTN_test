"""Bind the restricted rounding theorem to actual workload closure and both Arm archives."""
import json
from pathlib import Path
import re
import hint_row

HERE = Path(__file__).resolve().parent
KEY = 'G3.rounding'
RECORD = 'evidence/rounding-row.json'


def dependency_files(root, checked_modules):
    """Follow imports into the actual numerical implementation and workload sources."""
    roots = [root/'isa_research/semantic_closure/fp/numerics',
             root/'Solutions/FKS2Numerics.v2/applications/fks2_scalar_fp/lean',
             root, root/'isa_research/semantic_closure/fp', root/'isa_research/fp',
             root/'isa_research/fp_process']
    pending = list(checked_modules)
    seen = set()
    files = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        rel = Path(*name.split('.')).with_suffix('.lean')
        path = next((r/rel for r in roots if (r/rel).is_file()), None)
        if path is None:
            if name.startswith(('FreshFP.','ScalarProcess.','SemanticFP.','FKS2Scalar.','FFTWPoly.','IEANTN.')):
                raise ValueError('missing local FP proof or workload module '+name)
            continue
        files.add(path)
        pending.extend(re.findall(r'^(?:(?:public|private|meta) )*import ([\w.]+)',path.read_text(),re.M))
    for module in ('FreshFP/Binary64.lean','FreshFP/StrictReturn.lean','ScalarProcess/Result.lean'):
        if not any(path.as_posix().endswith('/'+module) for path in files):
            raise ValueError('missing implementation or numerical entry '+module)
    return {path.relative_to(root).as_posix():hint_row.digest(path) for path in sorted(files)}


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
                repository_sources=dependency_files(HERE.parents[1],data['checked_modules']),
                archives=[checked['a64_archive_sha256'],checked['sysreg_archive_sha256']], roots=roots,
                sha256={f.relative_to(HERE).as_posix():hint_row.digest(f) for f in sorted(files)},
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    if row['status'] != 'PROVED_EQUIVALENCE' or row['evidence'] != RECORD or receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('FP rounding and workload-closure evidence changed')

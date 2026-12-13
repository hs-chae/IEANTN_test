"""Reject genuine changes to raw decoding, permission handling and evidence references."""
from pathlib import Path
import os
import subprocess
import sys

import verify

HERE=Path(__file__).resolve().parent

def mutation(directory,module,original,replacement,expected):
    file=HERE/'LCMClosure'/f'{module}.lean'
    text=file.read_text()
    if text.count(original)!=1:
        raise ValueError('mutation point changed: '+module)
    local=directory/f'{module}.lean'
    local.write_text(text.replace(original,replacement))
    result=subprocess.run(['lean','-s','65536',str(local)],cwd=directory,capture_output=True,text=True)
    log=result.stdout+result.stderr
    (directory/f'{module}.log').write_text(log)
    if result.returncode==0 or expected not in log or 'unknown module' in log or 'does not exist' in log:
        raise ValueError(f'{module}: mutation control was ineffective or failed for another reason')
    print('SEMANTIC REJECTION '+module)


if __name__=='__main__':
    out=Path(sys.argv[1]).resolve()
    out.mkdir()
    mutation(out,'RawStore',
             'n ≠ 31#5 ∧ s.mem.canWrite (address s n m (k.getLsbD 0)) 8 = true := by',
             'n ≠ 31#5 ∧ s.mem.canWrite (address s n m (k.getLsbD 0)) 8 = false := by',
             'error:')
    mutation(out,'StateRelation','xregs : ∀ n : Fin 31,','xregs : ∀ n : Fin 33,','error:')
    try:
        verify.partial_evidence('LCMClosure/Endpoint.lean#missing_theorem')
    except ValueError as err:
        if 'absent declaration' not in str(err):
            raise
    else:
        raise ValueError('an absent declaration passed')
    print('ABSENT DECLARATION REJECTED')

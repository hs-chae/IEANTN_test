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


def review_control(directory):
    repo=directory/'review-fixture'
    repo.mkdir()
    def git(*args):
        return subprocess.check_output(['git','-c','user.name=Test reviewer','-c','user.email=test@example.invalid',
                                       *args],cwd=repo,text=True).strip()
    git('init','-q')
    outside=repo/'isa_research/fresh/ISAIndependent/Semantics.lean'
    outside.parent.mkdir(parents=True)
    outside.write_text('def pcStep := 4\n')
    git('add','.')
    git('commit','-qm','reviewed source')
    audited=git('rev-parse','HEAD')
    rel='isa_research/semantic_closure/review/final-approval.json'
    record=repo/rel
    record.parent.mkdir(parents=True)
    record.write_text('{}\n')
    git('add','.')
    git('commit','-qm','record same-tree review')
    verify.reviewed_tree(repo,audited,rel)
    outside.write_text('def pcStep := 8\n')
    git('commit','-qam','alter imported semantics')
    try:
        verify.reviewed_tree(repo,audited,rel)
    except subprocess.CalledProcessError:
        print('REJECTED POST-REVIEW CHANGE IN IMPORTED TREE')
    else:
        raise ValueError('post-review edit to imported kernel passed')


if __name__=='__main__':
    out=Path(sys.argv[1]).resolve()
    out.mkdir()
    review_control(out)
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

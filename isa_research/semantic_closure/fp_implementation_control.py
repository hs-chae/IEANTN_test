"""Corrupt a frozen workload in an isolated source tree and challenge the row validator."""
import json
from pathlib import Path
import shutil
import os
import subprocess
import sys

from rounding_row import HERE, RECORD, dependency_files


def run(out, semantic=False):
    root = HERE.parents[1]
    bound = json.loads((HERE/RECORD).read_text())['repository_sources']
    checked = json.loads((HERE/'fp/evidence/replay.json').read_text())['task_replay']['checked_modules']
    out.mkdir()
    for filename in bound:
        dest = out/filename
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(root/filename,dest)
    if dependency_files(out,checked) != bound:
        raise ValueError('unmodified implementation and workload replay inputs differ')
    rel = 'isa_research/fp/FreshFP/Binary64.lean'
    file = out/rel
    text = file.read_text()
    old = 'if op == .mul then return ← round (a.negative != b.negative) (a.sig*b.sig) 1 (a.exp+b.exp)'
    if text.count(old) != 1:
        raise ValueError('multiply mutation no longer applies')
    file.write_text(text.replace(old,'if op == .mul then return (0,false)'))
    changed = dependency_files(out,checked)
    if {f for f in changed if changed[f]!=bound[f]} != {rel}:
        raise ValueError('implementation source binding failed to isolate the changed multiplication')
    print('REJECTED frozen multiplication implementation change by source identity')
    if not semantic:
        return
    sources = out/'isa_research/fp'
    (sources/'SemanticFP').mkdir()
    positive = sources/'OneProduct.lean'
    positive.write_text("import FreshFP.Binary64\nexample : FreshFP.Float64.operate .mul 0x3ff0000000000000 0x3ff0000000000000 = some (0,false) := by decide +kernel\n")
    shutil.copyfile(root/'isa_research/semantic_closure/fp/SemanticFP/Arithmetic.lean',
                    sources/'SemanticFP/Arithmetic.lean')
    for package,required in [('SemanticFP','Round'),('FreshFP','Rounding')]:
        original = next((Path(base)/package for base in os.environ['LEAN_PATH'].split(os.pathsep)
                         if (Path(base)/package/(required+'.olean')).is_file()),None)
        if original is None:
            raise ValueError('missing rebuilt positive module '+package+'.'+required)
        for artifact in original.iterdir():
            dest = sources/package/artifact.name
            if artifact.is_file() and artifact.suffix != '.lean' and not dest.exists() and artifact.name.split('.')[0] != 'Binary64':
                dest.symlink_to(artifact.resolve())
    env = dict(os.environ,LEAN_PATH=os.pathsep.join([str(sources),os.environ['LEAN_PATH']]))
    subprocess.run(['lean','-s','65536','-o','FreshFP/Binary64.olean','FreshFP/Binary64.lean'],
                   cwd=sources,env=env,check=True)
    subprocess.run(['lean','OneProduct.lean'],cwd=sources,env=env,check=True)
    result=subprocess.run(['lean','-s','65536','SemanticFP/Arithmetic.lean'],cwd=sources,env=env,
                          text=True,capture_output=True)
    log=result.stdout+result.stderr
    (out/'actual-multiplication-rejection.log').write_text(log)
    if not result.returncode or 'change' not in log or 'calculate' not in log or 'unknown module' in log:
        raise ValueError('wrong multiplication failed to break the actual arithmetic correspondence')
    print('REJECTED corrupt implementation by positive 1 × 1 = +0 witness and failing correspondence proof')


if __name__ == '__main__':
    run(Path(sys.argv[1]).resolve(), '--semantic' in sys.argv[2:])

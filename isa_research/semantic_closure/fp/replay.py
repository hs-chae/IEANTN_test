"""Fresh task proofs using the frozen FP and scalar-process replay caches."""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NU_REV = '73fcf171b9d62f2a565e055850fd814d6432a393'
FFT_REV = '7f0e2cc1ef0f9b544c8c5b829502a460cfe009cc'
FFT_HASH = '1e01a3d765079511ed281b8e8c7df4af6f498cca261e4b56f6602e7f1296738e'
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = ['Reference','Normalize','Loops','Round','Reals','Arithmetic','Compare','Controls','Domain',
           'NuSteps','FFTSteps','Applications','Stops','NuError','FFTError','Audit']
AUDITED = {'round_eq_real', 'normalization_terminates', 'normalization_unique',
           'operate_eq_reference','compare_eq_reference','Nu.strictNuError',
           'Nu.actual_thresholds','Process.firstWrite','FFTError.scalarPolynomial','FFTError.vectorPolynomial'}

def git_blob(rev, filename):
    return subprocess.check_output(['git','show',rev+':'+filename],cwd=ROOT)

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline', required=True, type=Path, help='independent ISA replay output tree')
    p.add_argument('--packages', required=True, type=Path, help='package directory at root lake-manifest pins')
    p.add_argument('--archive', required=True, type=Path)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--negative', action='store_true', help='compile a deliberately corrupted tie rule')
    args = p.parse_args()
    subprocess.run(['python3',HERE/'source.py',args.archive.resolve()],check=True)
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='replay-',dir=out))
    obj = work/'objects'
    src = work/'source'
    cache = args.baseline.resolve()
    dep = [cache/'fp/.lake/build/lib/lean',cache/'fp-process']
    if not (dep[0]/'FreshFP/StrictReturn.olean').is_file() or not (dep[1]/'ScalarProcess/Result.olean').is_file():
        raise ValueError('rebuild the frozen FP and scalar-process proof inputs first')
    for package in json.loads((ROOT/'lake-manifest.json').read_text())['packages']:
        repo = args.packages.resolve()/package['name']
        rev = subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
        if rev != package['rev']:
            raise ValueError(f'package pin mismatch for {repo.name}')
        dep.append(repo/'.lake/build/lib/lean')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[obj,*dep])))
    compiler = subprocess.check_output(['elan','which','lean'],cwd=ROOT,text=True).strip()
    def write(rel, data):
        dest = src/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data)
    fp_bounds = 'CompilerValidation/FPBounds.lean'
    write(fp_bounds,git_blob(NU_REV,'compiler_validation/fp/source/'+fp_bounds))
    archive = git_blob(FFT_REV,'compiler_validation/fftw/source-proof.zip')
    if hashlib.sha256(archive).hexdigest() != FFT_HASH:
        raise ValueError('foreign FFTW math bundle mismatch')
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        for path in z.namelist():
            if re.fullmatch(r'FFTWPoly/[A-Za-z0-9_]+\.lean',path):
                write(path,z.read(path))
    roots = [src, ROOT/'Solutions/FKS2Numerics.v2/applications/fks2_scalar_fp/lean',ROOT,HERE]
    checked = set()
    def compile_module(module):
        if module in checked:
            return
        rel = Path(*module.split('.')).with_suffix('.lean')
        home = next((base for base in roots if (base/rel).is_file()),None)
        if home is None:
            return
        for imported in re.findall(r'^import ([\w.]+)',(home/rel).read_text(),re.M):
            compile_module(imported)
        dest = (obj/rel).with_suffix('.olean')
        dest.parent.mkdir(parents=True,exist_ok=True)
        cmd = [compiler,'-s','65536','-o',dest,rel]
        run = subprocess.run(cmd,cwd=home,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        (work/(module+'.log')).write_text(run.stdout)
        if run.returncode != 0:
            raise RuntimeError(f'{module}: {run.stdout[-4500:]}')
        if module.startswith('SemanticFP.') and ('uses `sorry`' in run.stdout or 'sorryAx' in run.stdout):
            raise RuntimeError(f'{module} has an unfinished proof')
        print('checked '+module,flush=True)
        checked.add(module)
    for module in MODULES:
        compile_module('SemanticFP.'+module)
    audit = (work/'SemanticFP.Audit.log').read_text()
    seen = {}
    for name, axioms in re.findall(r"'SemanticFP\.([^']+)' depends on axioms: \[([^\]]*)\]",audit,re.S):
        found = set(a.strip() for a in axioms.split(',') if a.strip())
        if not found <= FOUNDATIONS:
            raise ValueError(f'{name} uses {found-FOUNDATIONS}')
        seen[name] = sorted(found)
    for name in re.findall(r"'SemanticFP\.([^']+)' does not depend on any axioms",audit):
        seen[name] = []
    if seen.keys() != AUDITED:
        raise ValueError(f'audit root mismatch: {seen.keys() ^ AUDITED}')
    if args.negative:
        mutants = work/'mutant'
        (mutants/'SemanticFP').mkdir(parents=True)
        reference = (HERE/'SemanticFP/Reference.lean').read_text()
        if reference.count('q%2=1') != 1:
            raise ValueError('ambiguous rounding mutation')
        (mutants/'SemanticFP/Reference.lean').write_text(reference.replace('q%2=1','q%2=0'))
        for module in ['Normalize','Round']:
            shutil.copy(HERE/f'SemanticFP/{module}.lean',mutants/'SemanticFP')
        menv = dict(env,LEAN_PATH=os.pathsep.join([str(mutants),env['LEAN_PATH']]))
        for name in ['Reference','Normalize','Round']:
            stem = Path('SemanticFP')/name
            run = subprocess.run([compiler,'-s','65536','-o',stem.with_suffix('.olean'),
                                  stem.with_suffix('.lean')],cwd=mutants,env=menv,text=True,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            (work/f'mutant-{name}.log').write_text(run.stdout)
            if name != 'Round':
                run.check_returncode()
            elif run.returncode == 0 or 'unsolved goals' not in run.stdout:
                raise ValueError('corrupted tie rule escaped the semantic proof or failed for an unrelated reason')
    receipt = dict(checked_modules=sorted(checked),axioms=seen,tie_rule_mutation=args.negative,
                   audit_log=str(work/'SemanticFP.Audit.log'),scope='selected FP helpers and fixed workloads')
    (out/'fp-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(out/'fp-receipt.json')
if __name__ == '__main__':
    main()

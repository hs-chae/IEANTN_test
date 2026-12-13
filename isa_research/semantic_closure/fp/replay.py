"""Fresh task proofs using the frozen FP and scalar-process replay caches."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
NU_REV = '73fcf171b9d62f2a565e055850fd814d6432a393'
FFT_REV = '7f0e2cc1ef0f9b544c8c5b829502a460cfe009cc'
FFT_HASH = '1e01a3d765079511ed281b8e8c7df4af6f498cca261e4b56f6602e7f1296738e'
FOUNDATIONS = {'propext', 'Classical.choice', 'Quot.sound'}
MODULES = ['Clause','Guards','Reference','Normalize','Loops','Round','Reals','Arithmetic','Compare','Controls','Domain',
           'RangeBounds','UnpackCorrespondence','RoundCorrespondence','Operand','CompareSource','ExceptionalGuards','OperatorSource','NuSteps','FFTSteps','Applications','Stops','NuError','FFTError','Audit']
AUDITED = {'produced_word','returned_word_is_nearest','returned_word_tie_even','correct_word','nearest_even_grid','OperandBody.special_according_to_source','OperandBody.source_guards','RegisterSource.a64_eq','RegisterSource.handler_fields','UnpackSource.subnormal_range','NaNSource.quiet_eq','SpecialSource.encode_eq','RoundSource.round_agrees','NormalizeSource.normalization_total','RoundSource.pack_eq','UnpackSource.cases64','UnpackSource.project_zero','UnpackSource.read_status','StatusSource.process_eq',
           'CompareSource.full_eq','Guard.source_parses','Arm.binary_source_agrees','round_eq_real', 'normalization_terminates', 'normalization_unique',
           'exact_range_of_admissible','operate_eq_reference','compare_eq_reference','Nu.strictNuError',
           'Nu.actual_thresholds','Process.firstWrite','FFTError.scalarPolynomial','FFTError.vectorPolynomial'}

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline', type=Path, help='reuse the frozen independent FP/process olean cache; omit to rebuild from the checkout')
    p.add_argument('--packages', required=True, type=Path, help='package directory at root lake-manifest pins')
    p.add_argument('--archive', required=True, type=Path)
    p.add_argument('--out', required=True, type=Path)
    p.add_argument('--sysregs',type=Path,help='local pinned 2019 system-register archive; fetched from Arm when omitted')
    p.add_argument('--negative', action='store_true', help='compile a deliberately corrupted tie rule')
    args = p.parse_args()
    out = args.out.resolve()
    out.mkdir(parents=True,exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix='replay-',dir=out))
    source_input = work/'official-input'
    source_cmd=['python3',HERE/'source.py',args.archive.resolve(),'--emit',source_input]
    if args.sysregs:
        source_cmd.extend(['--sysregs',args.sysregs.resolve()])
    subprocess.run(source_cmd,check=True)
    obj = work/'objects'
    dep = []
    if args.baseline:
        cache = args.baseline.resolve()
        frozen = work/'frozen-modules'
        frozen.mkdir()
        for name, source, required in [
                ('FreshFP',cache/'fp/.lake/build/lib/lean/FreshFP','StrictReturn'),
                ('ScalarProcess',cache/'fp-process/ScalarProcess','Result')]:
            if not (source/(required+'.olean')).is_file():
                raise ValueError('incomplete independent FP/process cache')
            (frozen/name).symlink_to(source,target_is_directory=True)
        dep = [frozen]
    for package in json.loads((ROOT/'lake-manifest.json').read_text())['packages']:
        repo = args.packages.resolve()/package['name']
        rev = subprocess.check_output(['git','rev-parse','HEAD'],cwd=repo,text=True).strip()
        if rev != package['rev']:
            raise ValueError(f'package pin mismatch for {repo.name}')
        dep.append(repo/'.lake/build/lib/lean')
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[obj,*dep])))
    compiler = subprocess.check_output(['elan','which','lean'],cwd=ROOT,text=True).strip()
    numerics = HERE/'numerics'
    provenance = json.loads((numerics/'PROVENANCE.json').read_text())
    if provenance['nu_commit'] != NU_REV or provenance['fftw_commit'] != FFT_REV or provenance['fftw_zip_sha256'] != FFT_HASH:
        raise ValueError('unexpected historical numeric proof source')
    for rel, entry in provenance['source_files'].items():
        if hashlib.sha256((numerics/rel).read_bytes()).hexdigest() != entry['sha256']:
            raise ValueError(f'numeric proof source changed: {rel}')
    roots = [source_input,numerics,ROOT/'Solutions/FKS2Numerics.v2/applications/fks2_scalar_fp/lean',ROOT,HERE]
    if not args.baseline:
        roots.extend([ROOT/'isa_research/fp',ROOT/'isa_research/fp_process'])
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
        if module.startswith('SemanticFP.') and 'uses `sorry`' in run.stdout:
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
        shutil.copytree(obj/'SemanticFP',mutants/'SemanticFP')
        shutil.copytree(obj/'SemanticFPInput',mutants/'SemanticFPInput')
        menv = dict(env,LEAN_PATH=os.pathsep.join([str(mutants),env['LEAN_PATH']]))
        def mutate_run(name, expected_pass):
            stem = Path(*name.split('.'))
            run = subprocess.run([compiler,'-s','65536','-o',stem.with_suffix('.olean'),
                                  stem.with_suffix('.lean')],cwd=mutants,env=menv,text=True,
                                  stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            (work/f'mutant-{name}.log').write_text(run.stdout)
            if expected_pass:
                run.check_returncode()
            elif run.returncode == 0 or not any(marker in run.stdout for marker in
                    ('unsolved goals','Tactic `rfl` failed')):
                raise ValueError(f'{name} semantic mutation escaped or failed for another reason')
        official = (source_input/'SemanticFPInput/ArmFP.lean').read_text()
        old_bit = "int_mant<0> == '1'"
        if official.count(old_bit) != 1:
            raise ValueError('ambiguous raw ASL tie clause')
        (mutants/'SemanticFPInput/ArmFP.lean').write_text(official.replace(old_bit,"int_mant<0> == '0'"))
        mutate_run('SemanticFPInput.ArmFP',False)
        shutil.copy(obj/'SemanticFPInput/ArmFP.olean',mutants/'SemanticFPInput')
        raw = (source_input/'SemanticFPInput/Guards.lean').read_text()
        original = 'elsif zero1 && zero2 && sign1 == NOT(sign2) then'
        if raw.count(original) != 1:
            raise ValueError('ambiguous FPSub signed-zero guard')
        corrupted = raw.replace(original, 'elsif zero1 && zero2 && sign1 == sign2 then')
        (mutants/'SemanticFPInput/Guards.lean').write_text(corrupted)
        mutate_run('SemanticFPInput.Guards',True)
        (mutants/'GuardMutation.lean').write_text(
            'import SemanticFPInput.Guards\nopen SemanticFP.Guard\n'
            'example : parse (SemanticFPInput.subGuardLines[3]!) = some '
            '(.and (.and (.var .zero1) (.var .zero2)) '
            '(.eq (.var .sign1) (.neg (.var .sign2)))) := by cbv\n')
        mutate_run('GuardMutation',False)
        shutil.copy(obj/'SemanticFPInput/Guards.olean',mutants/'SemanticFPInput')
        procedures = (source_input/'SemanticFPInput/Procedures.lean').read_text()
        def mutate_procedure(old, new, module):
            if procedures.count(old) != 1:
                raise ValueError('ambiguous mutation of '+module)
            (mutants/'SemanticFPInput/Procedures.lean').write_text(procedures.replace(old,new))
            mutate_run('SemanticFPInput.Procedures',True)
            shutil.copy(HERE/f'SemanticFP/{module}.lean',mutants/'SemanticFP')
            mutate_run('SemanticFP.'+module,False)
        mutate_procedure('"exp64", ")", "-", "1023"', '"exp64", ")", "-", "1024"', 'UnpackSource')
        mutate_procedure('"FPExc_Inexact", "cumul", "=", "4"', '"FPExc_Inexact", "cumul", "=", "3"', 'StatusSource')
        mutate_procedure('"FPExc_DivideByZero", ",", "fpcr", ")", ";"',
                         '"FPExc_InvalidOp", ",", "fpcr", ")", ";"', 'OperandBody')
        mutate_procedure('"int_mant", "DIV", "2", ";"', '"int_mant", "DIV", "4", ";"', 'RoundSource')
        shutil.copy(obj/'SemanticFPInput/Procedures.olean',mutants/'SemanticFPInput')
        registers=(source_input/'SemanticFPInput/Registers.lean').read_text()
        if registers.count('("IXC", 4, 4)') != 1:
            raise ValueError('ambiguous IXC register-field mutation')
        (mutants/'SemanticFPInput/Registers.lean').write_text(registers.replace('("IXC", 4, 4)','("IXC", 3, 3)'))
        mutate_run('SemanticFPInput.Registers',True)
        shutil.copy(HERE/'SemanticFP/RegisterSource.lean',mutants/'SemanticFP')
        mutate_run('SemanticFP.RegisterSource',False)
        shutil.copy(obj/'SemanticFPInput/Registers.olean',mutants/'SemanticFPInput')
        (mutants/'FreshFP').mkdir()
        impl = (ROOT/'isa_research/fp/FreshFP/Binary64.lean').read_text()
        if impl.count('q%2 == 1') != 1:
            raise ValueError('ambiguous frozen rounding tie rule')
        (mutants/'FreshFP/Binary64.lean').write_text(impl.replace('q%2 == 1','q%2 == 0'))
        shutil.copy(ROOT/'isa_research/fp/FreshFP/Rounding.lean',mutants/'FreshFP')
        for module in ['Normalize','Round']:
            shutil.copy(HERE/f'SemanticFP/{module}.lean',mutants/'SemanticFP')
        for module in ['FreshFP.Binary64','FreshFP.Rounding','SemanticFP.Normalize','SemanticFP.Round']:
            mutate_run(module,module != 'SemanticFP.Round')
    receipt = dict(checked_modules=sorted(checked),axioms=seen,tie_rule_mutation=args.negative,raw_source_tie_mutation=args.negative, raw_guard_mutation=args.negative,
                   unpack_bias_mutation=args.negative, exception_index_mutation=args.negative,
                   rounding_carry_mutation=args.negative, register_field_mutation=args.negative,
                   division_exception_mutation=args.negative,
                   audit_log=str(work/'SemanticFP.Audit.log'),scope='selected FP helpers and fixed workloads')
    (out/'fp-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(out/'fp-receipt.json')
if __name__ == '__main__':
    main()

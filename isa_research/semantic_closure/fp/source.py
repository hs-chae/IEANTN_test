"""Bind reviewed XML sections to the 2019 Arm archive without redistributing ASL."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile
from source_rows import emit_rows
import sysreg_source
import xml.etree.ElementTree as ET

ROOT = Path(__file__).resolve().parent
ARCHIVE_HASH = '723947251538992fcdfc6ca64223f2b410808df25461b012b42997db45edaa65'
HELPERS = {'FPAdd', 'FPSub', 'FPDiv', 'FPMul', 'FPZero', 'FPCompare',
           'FPRound', 'FPUnpack', 'FPUnpackBase', 'FPProcessNaNs',
           'FPProcessException', 'FPProcessNaN', 'FPDefaultNaN', 'FPInfinity', 'FPMaxNormal', 'FPRoundingMode', 'VFPExpandImm', 'FPDecodeRounding',
           'ConditionHolds', 'CheckFPAdvSIMDEnabled64', 'FPCRType'}
INSNS = {'fadd_float', 'fsub_float', 'fmul_float', 'fdiv_float', 'fcmpe_float',
         'fcsel_float', 'fmul_advsimd_vec', 'fadd_advsimd', 'fmov_float_imm',
         'fmov_float_gen', 'movi_advsimd', 'dup_advsimd_gen'}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def manifest(archive):
    with archive.open('rb') as raw:
        if hashlib.file_digest(raw, 'sha256').hexdigest() != ARCHIVE_HASH:
            raise ValueError('unexpected archive hash')
    output = {}
    with tarfile.open(archive, 'r:gz') as source:
        for member in source:
            stem = Path(member.name).stem
            if stem not in INSNS | {'shared_pseudocode'} or not member.name.endswith('.xml'):
                continue
            raw = source.extractfile(member).read()
            sections = []
            for section in ET.fromstring(raw).iter('ps'):
                name = section.attrib['name']
                if stem == 'shared_pseudocode' and name.split('/')[-1] not in HELPERS:
                    continue
                for body in section.findall('pstext'):
                    text = ''.join(body.itertext())
                    sections.append(dict(name=name, section=body.get('section'),
                                         text_sha256=sha(text.encode()),
                                         calls=sorted({a.get('link') for a in body.iter('a')
                                                       if a.get('link','').startswith('impl-')})))
            output[stem] = dict(file=member.name, sha256=sha(raw), sections=sections)
    if output.keys() != INSNS | {'shared_pseudocode'}:
        raise ValueError('missing XML file')
    if {s['name'].split('/')[-1] for s in output['shared_pseudocode']['sections']} != HELPERS:
        raise ValueError('missing shared helper')
    return {'archive_sha256': ARCHIVE_HASH, 'files': output}

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('archive', type=Path)
    parser.add_argument('--write', action='store_true')
    parser.add_argument('--emit',type=Path,help='write official selected raw ASL input for the Lean checker')
    parser.add_argument('--sysregs',type=Path,help='local pinned system-register archive; fetched from Arm when omitted')
    args = parser.parse_args()
    doc = manifest(args.archive)
    target = ROOT / 'arm-source.json'
    if args.write:
        target.write_text(json.dumps(doc, indent=2, sort_keys=True)+'\n')
    elif json.loads(target.read_text()) != doc:
        raise SystemExit('Arm FP source binding mismatch')
    if args.emit:
        with tarfile.open(args.archive, 'r:gz') as tf:
            xml = ET.fromstring(tf.extractfile(doc['files']['shared_pseudocode']['file']).read())
        body, = [e for e in xml.iter('ps') if e.get('name','').endswith('/FPRound')]
        lines = ''.join(body.find('pstext').itertext()).splitlines()
        ix, = [i for i,line in enumerate(lines) if line.strip() == 'when FPRounding_TIEEVEN']
        clause = lines[ix+1].strip()
        if not clause.startswith('round_up ='):
            raise ValueError('missing TIEEVEN assignment')
        target = args.emit/'SemanticFPInput/ArmFP.lean'
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_text('import SemanticFP.Clause\nnamespace SemanticFPInput\n'
            + 'def rawRoundingAssignment : String := '+json.dumps(clause)+'\n'
            + 'theorem raw_parses : SemanticFP.Clause.parse rawRoundingAssignment = '
              'some SemanticFP.Clause.tieEven := by cbv\n'
              'def roundClause := (SemanticFP.Clause.parse rawRoundingAssignment).get '
              '(by rw [raw_parses]; rfl)\n'
              'theorem clause_eq : roundClause = SemanticFP.Clause.tieEven := '
              'by simp [roundClause,raw_parses]\nend SemanticFPInput\n')
        emit_rows(xml, args.emit/'SemanticFPInput/Procedures.lean')
        statements = []
        for name, op in [('FPAdd','add'),('FPSub','sub'),('FPMul','mul'),('FPDiv','div')]:
            helper, = [e for e in xml.iter('ps') if e.get('name','').endswith('/'+name)]
            body_lines = ''.join(helper.find('pstext').itertext()).splitlines()
            line, = [l.strip() for l in body_lines
                     if 'value1' in l and 'value2' in l and
                     (l.strip().startswith('result_value =') or l.strip().startswith('result = FPRound('))]
            tag = 'value' if op in {'add','sub'} else 'round'
            statements.append(f'def {op}Line : String := '+json.dumps(line))
            statements.append(f'theorem {op}Parsed : SemanticFP.Clause.parseArithmetic {op}Line = '
                              f'some (.{tag} (.binary .{op} .operand1 .operand2)) := by cbv')
            statements.append(f'def {op}Stmt := (SemanticFP.Clause.parseArithmetic {op}Line).get '
                              f'(by rw [{op}Parsed]; rfl)')
            statements.append(f'theorem {op}Statement : {op}Stmt = .{tag} (.binary .{op} .operand1 .operand2) := '
                              f'by simp [{op}Stmt,{op}Parsed]')
        dst = args.emit/'SemanticFPInput/Operators.lean'
        dst.write_text('import SemanticFP.Clause\nnamespace SemanticFPInput\n'+'\n'.join(statements)
                       +'\nend SemanticFPInput\n')
        # Preserve raw, ordered outer branches. The guard language in Lean parses the
        # original lexical condition including if/elsif and its trailing then.
        gates = []
        for name, op in [('FPAdd','add'),('FPSub','sub'),('FPMul','mul'),('FPDiv','div')]:
            helper, = [e for e in xml.iter('ps') if e.get('name','').endswith('/'+name)]
            body_lines = ''.join(helper.find('pstext').itertext()).splitlines()
            guards = [l.strip() for l in body_lines if l.startswith(('        if ','        elsif '))]
            if not guards or not guards[0].startswith('if ') or any(not line.startswith('elsif ') for line in guards[1:]):
                raise ValueError(f'wrong guard order in {name}')
            gates.append(f'def {op}GuardLines : List String := ['+', '.join(map(json.dumps,guards))+']')
        (args.emit/'SemanticFPInput/Guards.lean').write_text('import SemanticFP.Guards\nnamespace SemanticFPInput\n'
            +'\n'.join(gates)+'\nend SemanticFPInput\n')
    sysreg_source.check(args.sysregs,args.emit,args.write)
    print(f'{len(INSNS)} instruction files and {len(HELPERS)} shared helper names matched')

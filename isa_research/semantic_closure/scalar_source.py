"""Emit the pinned raw Arm scalar decoder diagrams, ASL bodies and register/trap helpers."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tarfile
from xml.etree import ElementTree as ET

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / 'fp'))
from source import ARCHIVE_HASH
from source_rows import rows

OPS = {'Add': 'fadd_float', 'Sub': 'fsub_float', 'Mul': 'fmul_float', 'Div': 'fdiv_float'}
HELPERS = {
    'V': 'aarch64/functions/registers/V',
    'Wrapper': 'aarch64/exceptions/traps/CheckFPAdvSIMDEnabled64',
    'Access': 'aarch64/exceptions/traps/AArch64.CheckFPAdvSIMDEnabled',
    'Trap': 'aarch64/exceptions/traps/AArch64.CheckFPAdvSIMDTrap',
}


def lines(name, body):
    raw = rows(''.join(body.itertext()))
    cells = [f'({indent}, [' + ', '.join(map(json.dumps, tokens)) + '])' for indent, tokens in raw]
    return f'def {name} : List (Nat × List String) := [\n  ' + ',\n  '.join(cells) + ']\n'


def emit(archive, target):
    with archive.open('rb') as src:
        if hashlib.file_digest(src, 'sha256').hexdigest() != ARCHIVE_HASH:
            raise ValueError('unexpected 2019 Arm XML archive')
    manifest = json.loads((HERE / "fp/arm-source.json").read_text())["files"]
    defs = []
    with tarfile.open(archive) as src:
        def xml(name):
            record = manifest[name]
            raw = src.extractfile(record['file']).read()
            if hashlib.sha256(raw).hexdigest() != record['sha256']:
                raise ValueError(f'wrong XML member for {name}')
            return ET.fromstring(raw)
        for op, file in OPS.items():
            doc = xml(file)
            diagram, = doc.iter('regdiagram')
            boxes = []
            for box in diagram.findall('box'):
                bits = ''.join(''.join(box.itertext()).split())
                boxes.append(f'({int(box.get("hibit"))}, {int(box.get("width","1"))}, '
                             f'{json.dumps(box.get("name",""))}, {json.dumps(bits)})')
            defs.append(f'def diagram{op} : List (Nat × Nat × String × String) := [' + ', '.join(boxes) + ']\n')
            for section in ['Decode', 'Execute']:
                body, = [b for p in doc.iter('ps') for b in p.findall('pstext') if b.get('section') == section]
                defs.append(lines(section.lower()+op, body))
        shared = xml('shared_pseudocode')
        for dest, name in HELPERS.items():
            body, = [b for p in shared.iter('ps') if p.get('name') == name for b in p.findall('pstext')]
            defs.append(lines('rows'+dest, body))
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text('namespace ScalarXML\n' + '\n'.join(defs) + 'end ScalarXML\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    emit(args.archive, args.output)

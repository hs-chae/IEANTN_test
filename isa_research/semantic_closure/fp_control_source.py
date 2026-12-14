"""Extract the scalar comparison and conditional-select class and encoding diagrams."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile
from xml.etree import ElementTree as ET

from scalar_source import ARCHIVE_HASH, HERE, lines

FORMS = {'Cmp':('fcmpe_float',('FCMPE_D_floatcmp','FCMPE_DZ_floatcmp')),
         'Sel':('fcsel_float',('FCSEL_D_floatsel',))}


def boxes(node):
    result = []
    for box in node.findall('box'):
        cells = []
        for cell in box.findall('c'):
            bits = (cell.text or '.').strip()
            width = int(cell.get('colspan','1'))
            if len(bits)!=1 or bits not in '01.xz':
                raise ValueError(f'unrecognized encoding cell {bits!r}')
            cells.append(bits*width)
        pattern = ''.join(cells)
        width = int(box.get('width','1'))
        if len(pattern)!=width:
            raise ValueError('diagram cell widths do not exhaust the box')
        result.append(f'({int(box.get("hibit"))}, {width}, {json.dumps(box.get("name",""))}, {json.dumps(pattern)})')
    return '['+', '.join(result)+']'


def emit(archive, target):
    with archive.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest()!=ARCHIVE_HASH:
            raise ValueError('wrong Arm archive')
    manifest=json.loads((HERE/'fp/arm-source.json').read_text())['files']
    result=[]
    with tarfile.open(archive) as src:
        def xml(name):
            record=manifest[name]
            data=src.extractfile(record['file']).read()
            if hashlib.sha256(data).hexdigest()!=record['sha256']:
                raise ValueError('wrong Arm XML member '+name)
            return ET.fromstring(data)
        for key,(name,encodings) in FORMS.items():
            doc=xml(name)
            diagram,=doc.iter('regdiagram')
            result.append(f'def class{key} : List Box := '+boxes(diagram))
            for variant in encodings:
                enc,=[e for e in doc.iter('encoding') if e.get('name')==variant]
                result.append('def '+variant+' : List Box := '+boxes(enc))
            for section in ('Decode','Execute'):
                body,=[b for b in doc.iter('pstext') if b.get('section')==section]
                result.append(lines(section.lower()+key,body))
        shared=xml('shared_pseudocode')
        zero,=[b for p in shared.iter('ps') if p.get('name','').split('/')[-1]=='FPZero' for b in p.findall('pstext')]
        result.append(lines('fpZero',zero))
    target.parent.mkdir(parents=True,exist_ok=True)
    target.write_text('namespace ControlXML\nabbrev Box := Nat × Nat × String × String\n'+'\n'.join(result)+'\nend ControlXML\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    emit(args.archive,args.output)

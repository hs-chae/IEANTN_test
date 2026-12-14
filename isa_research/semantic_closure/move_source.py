"""Bind the DUP and scalar-immediate FMOV instructions and their original helper bodies."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import tarfile
from xml.etree import ElementTree as ET

from fp_control_source import boxes
from scalar_source import ARCHIVE_HASH, HERE, lines

FORMS = {'Dup': ('dup_advsimd_gen', 'DUP_asimdins_DR_r'),
         'Imm': ('fmov_float_imm', 'FMOV_D_floatimm')}
HELPERS = {'lowest':'shared/functions/common/LowestSetBit',
           'gpr':'aarch64/functions/registers/X',
           'expand':'shared/functions/float/vfpexpandimm/VFPExpandImm'}


def emit(archive, output):
    with archive.open('rb') as f:
        if hashlib.file_digest(f,'sha256').hexdigest() != ARCHIVE_HASH:
            raise ValueError('wrong Arm archive')
    with (HERE.parent/'fp/audit/arm-forms.tsv').open() as f:
        forms = {r['form']:r for r in csv.DictReader(f,delimiter='\t')}
    shared = json.loads((HERE/'fp/arm-source.json').read_text())['files']['shared_pseudocode']
    content = []
    with tarfile.open(archive) as tar:
        def xml(path, digest):
            raw = tar.extractfile(path).read()
            if hashlib.sha256(raw).hexdigest() != digest:
                raise ValueError('unexpected input '+path)
            return ET.fromstring(raw)
        for short,(name,selected) in FORMS.items():
            path = shared['file'].rsplit('/',1)[0]+'/'+name+'.xml'
            tree = xml(path,forms[name]['sha256'])
            base, = tree.iter('regdiagram')
            encodings = list(tree.iter('encoding'))
            if len(encodings) != int(forms[name]['encoding_count']):
                raise ValueError('incorrect encoding inventory')
            encoding, = [e for e in encodings if e.get('name') == selected]
            content += ['def class'+short+' : List Box := '+boxes(base),
                        'def encoding'+short+' : List Box := '+boxes(encoding)]
            for kind in ('Decode','Execute'):
                body, = [b for b in tree.iter('pstext') if b.get('section') == kind]
                content.append(lines(kind.lower()+short,body))
        tree = xml(shared['file'],shared['sha256'])
        for label, ps in HELPERS.items():
            body, = [b for node in tree.iter('ps') if node.get('name') == ps for b in node.findall('pstext')]
            content.append(lines(label,body))
    output.parent.mkdir(parents=True,exist_ok=True)
    output.write_text('namespace MoveXML\nabbrev Box := Nat × Nat × String × String\n'+'\n'.join(content)+'\nend MoveXML\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    args = parser.parse_args()
    emit(args.archive,args.output)

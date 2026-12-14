"""Emit raw 2019 Arm Advanced SIMD diagrams, instruction bodies and lane selection."""
import argparse
import hashlib
import json
from pathlib import Path
import tarfile
from xml.etree import ElementTree as ET

from fp_control_source import boxes
from scalar_source import ARCHIVE_HASH, HERE, lines


def emit(archive, dest):
    with archive.open('rb') as source:
        if hashlib.file_digest(source, 'sha256').hexdigest() != ARCHIVE_HASH:
            raise ValueError('unexpected Arm XML release')
    manifest = json.loads((HERE / 'fp/arm-source.json').read_text())['files']
    sections = []
    forms = [('Add', 'fadd_advsimd', 'FADD_asimdsame_only'), ('Mul', 'fmul_advsimd_vec', 'FMUL_asimdsame_only')]
    with tarfile.open(archive) as tar:
        def xml(key):
            item = manifest[key]
            data = tar.extractfile(item['file']).read()
            if hashlib.sha256(data).hexdigest() != item['sha256']:
                raise ValueError('unexpected Arm member ' + key)
            return ET.fromstring(data)
        for short, key, encoding in forms:
            tree = xml(key)
            half_name = encoding.replace('same_only', 'samefp16_only')
            classes = {c.get('id'): c for c in tree.iter('iclass')}
            if set(classes) != {encoding, half_name}:
                raise ValueError('unaccounted precision class in ' + key)
            half = classes[half_name]
            half_encoding, = half.findall('encoding')
            if half_encoding.get('name') != half_name:
                raise ValueError('wrong half-precision encoding in ' + key)
            sections.extend(['def halfClass' + short + ' : List Box := ' + boxes(half.find('regdiagram')),
                             'def halfEncoding' + short + ' : List Box := ' + boxes(half_encoding)])
            cls = classes[encoding]
            patch, = [e for e in cls.findall('encoding') if e.get('name') == encoding]
            diagram, = cls.iter('regdiagram')
            sections.extend(['def class' + short + ' : List Box := ' + boxes(diagram),
                             'def encoding' + short + ' : List Box := ' + boxes(patch)])
            for where, scope in [('Decode', cls), ('Execute', tree)]:
                body, = [p for p in scope.iter('pstext') if p.get('section') == where]
                sections.append(lines(where.lower() + short, body))
        node, = [p for p in xml('shared_pseudocode').iter('ps') if p.get('name') == 'shared/functions/common/Elem']
        body, = node.findall('pstext')
        sections.append(lines('elem', body))
    dest.parent.mkdir(exist_ok=True, parents=True)
    dest.write_text('namespace VectorXML\nabbrev Box := Nat × Nat × String × String\n' +
                    '\n'.join(sections) + '\nend VectorXML\n')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('dest', type=Path)
    args = parser.parse_args()
    emit(args.archive, args.dest)

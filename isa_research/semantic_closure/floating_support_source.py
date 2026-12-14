"""Export every Arm encoding diagram of the eight forms compared to native s2n."""
import argparse
import csv
import hashlib
import json
from pathlib import Path
import tarfile
from xml.etree import ElementTree as ET

from fp_control_source import boxes
from scalar_source import ARCHIVE_HASH, HERE

FORMS = ('fadd_float','fsub_float','fmul_float','fdiv_float','fadd_advsimd',
         'fmul_advsimd_vec','fmov_float_imm','fcmpe_float')


def emit(archive, output):
    with archive.open('rb') as stream:
        if hashlib.file_digest(stream,'sha256').hexdigest() != ARCHIVE_HASH:
            raise ValueError('unexpected Arm XML revision')
    with (HERE.parent/'fp/audit/arm-forms.tsv').open() as stream:
        records = {r['form']:r for r in csv.DictReader(stream,delimiter='\t')}
    shared = json.loads((HERE/'fp/arm-source.json').read_text())['files']['shared_pseudocode']['file']
    entries = []
    with tarfile.open(archive) as tar:
        for form in FORMS:
            ref = records[form]
            source = tar.extractfile(shared.rsplit('/',1)[0]+'/'+form+'.xml').read()
            if hashlib.sha256(source).hexdigest() != ref['sha256']:
                raise ValueError('changed source '+form)
            tree = ET.fromstring(source)
            total = 0
            for cls in tree.iter('iclass'):
                diagram, = cls.findall('regdiagram')
                for variant in cls.findall('encoding'):
                    entries.append('  ('+', '.join((json.dumps(form),json.dumps(variant.attrib['name']),
                                                   boxes(diagram),boxes(variant)))+')')
                    total += 1
            if total != int(ref['encoding_count']) or not total:
                raise ValueError('missing encoding in '+form)
    output.write_text('namespace AbsentXML\nabbrev Box := Nat × Nat × String × String\n'
                      'def encodings : List (String × String × List Box × List Box) := [\n'
                      + ',\n'.join(entries)+']\nend AbsentXML\n')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    emit(args.archive,args.output)

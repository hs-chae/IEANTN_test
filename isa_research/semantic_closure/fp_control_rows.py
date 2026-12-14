"""Validate the admitted FCMPE and FCSEL rows against their physical workloads."""
import csv
import json
from pathlib import Path
import re
import struct
import subprocess
import sys

import hint_row
from identity import primecover
from rounding_row import dependency_files

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
REVIEW = HERE/'review/round13'
LOG = 'evidence/fp-control-workload-lean.txt'
RECORD = 'evidence/fp-control-workload.json'
KEYS = ('G3.form.fcmpe_float', 'G3.form.fcsel_float')
ROWS = {
    'G3.form.fcmpe_float': 'OriginalClosure.FPControl.Raw.compare_states',
    'G3.form.fcsel_float': 'OriginalClosure.FPControl.Raw.select_states',
}


def primecover_words(spec):
    image = ROOT/'binary_lcm/image'
    elf = image/'primecover.elf'
    artifact = primecover(elf, image/'MANIFEST.json')['artifact']
    if artifact != spec['integer_artifact']:
        raise ValueError('wrong PrimeCover executable or segments')
    data = elf.read_bytes()
    producer = {}
    ranges = {}
    for segment in artifact['segments']:
        if not segment['flags'] & 1:
            continue
        start, size, address = (segment[k] for k in ('file_offset', 'file_size', 'va'))
        if size != segment['memory_size'] or (address | size) % 4 or start+size > len(data):
            raise ValueError('non-word or uninitialized executable segment')
        ranges[hex(address)] = size//4
        for i, (word,) in enumerate(struct.iter_unpack('<I', data[start:start+size])):
            # Widen type bits to all precisions and ignore Rm for compare-zero.
            if word & 0xff20fc17 == 0x1e202010 or word & 0xff200c00 == 0x1e200c00:
                raise ValueError(f'unexpected floating control in PrimeCover at {address+4*i:#x}')
            if address == 0x400000:
                producer[address+4*i] = word
    with (HERE.parent/'fresh/audit/words.csv').open() as file:
        fixed = {int(r['virtual_address'], 0): int(r['elf_word'], 0) for r in csv.DictReader(file)}
    if producer != fixed or ranges != {'0x400000': 41, '0x410000': 20}:
        raise ValueError('incomplete PrimeCover producer or harness')
    return ranges


def proof_sources(roots, extra=()):
    modules = list(roots)
    paths = set()
    while modules:
        name = modules.pop()
        rel = Path(*name.split('.')).with_suffix('.lean')
        source = next((p/rel for p in (HERE, REVIEW, HERE/'asl', *extra) if (p/rel).is_file()), None)
        if source is not None and source not in paths:
            paths.add(source)
            modules.extend(re.findall(r'^import ([\w.]+)', source.read_text(), re.M))
    return paths


def receipt(spec):
    static = json.loads(subprocess.check_output([sys.executable, '-I', REVIEW/'control_elf.py']))
    witnessed = json.loads((REVIEW/'physical.json').read_text())
    del witnessed['nu-fenv-strict.elf']['qemu']
    if static != witnessed:
        raise ValueError('physical floating ABI inventory differs from the reviewed ELF sources')
    paths = proof_sources(['OriginalClosure.FPRawAudit', 'ControlAudit'])
    fp_replay = json.loads((HERE/'fp/evidence/replay.json').read_text())
    checked = fp_replay['task_replay']['checked_modules']
    numerical = dependency_files(ROOT, checked)
    paths.update([HERE/LOG, REVIEW/'physical.json', REVIEW/'control_elf.py', REVIEW/'kernel.txt',
                  HERE/'fp_control_source.py', HERE/'scalar_source.py', HERE/'fp_control_mutations.py',
                  HERE/'fp/arm-source.json', HERE/'fp/replay.py'])
    lines = (HERE/LOG).read_text()
    for root in [*ROWS.values(), 'OriginalClosure.FPControl.Raw.application',
                 'OriginalClosure.FPControl.Raw.scheduled_enclosure', 'RoundThirteen.decoder_iff_table',
                 'RoundThirteen.other_decoders_absent', 'RoundThirteen.admission_boundary']:
        if 'CHECKED '+root+':' not in lines:
            raise ValueError('missing elaborated theorem '+root)
    return {
        'roots': ROWS,
        'domain': 'Every admitted compare and select in the frozen workload. Strict ν at FPCR zero; finite compare operands, represented flags and all admitted scheduling choices. The machine proof classifies source trap entry separately.',
        'reported_artifacts': spec['artifacts'],
        'primecover_executable_words': primecover_words(spec),
        'numerical_sources': numerical,
        'proof_files': {p.relative_to(ROOT).as_posix(): hint_row.digest(p) for p in sorted(paths)},
        'authority_archives': [fp_replay['a64_archive_sha256'], fp_replay['sysreg_archive_sha256']],
        'unresolved_dependencies': ['G0', 'G1', 'G3.compare'],
        'replay': 'python3 isa_research/semantic_closure/verify.py --replay',
    }


def validate(spec, row):
    if row['id'] not in KEYS or row['status'] != 'PROVED_REFINEMENT' or row['evidence'] != RECORD:
        raise ValueError('incorrect admitted floating-control obligation')
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('floating-control source, physical coverage or kernel receipt changed')

"""Tie original s2n four-byte absence to Arm diagrams and all executable ELF words."""
import contextlib
import io
import json
from pathlib import Path
import re

from floating_support_source import FORMS
from fp_control_rows import proof_sources
from hint_row import digest
from hol_bridge.physical_emit import emit
from workload_words import images

HERE = Path(__file__).resolve().parent
KEYS = {'G5.form.' + form for form in FORMS}
RECORD = 'evidence/floating-support.json'
AUDIT = 'evidence/floating-support-lean.txt'
CERT = HERE/'OriginalClosure/floating-absence.cert'
MODULES = ('FloatingTokens', 'FloatingTerms', 'FloatingAbsence', 'MaskCardinality',
           'FloatingCoverage', 'FloatingCensus', 'FloatingApplications', 'FloatingAudit')


def generated(cert, literal):
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        emit(cert, literal, 'OriginalClosure.FloatingTokens')
    return output.getvalue().encode()


def native_masks(cert):
    if cert.read_bytes() != CERT.read_bytes():
        raise ValueError('the original floating absence formulas changed')
    for module, literal in [('FloatingTokens', True), ('FloatingTerms', False)]:
        if generated(cert, literal) != (HERE/'OriginalClosure'/(module+'.lean')).read_bytes():
            raise ValueError('the emitted Lean term differs from its original HOL conclusion')
    cubes = {}
    for line in cert.read_text().splitlines():
        root, term = line.split(' ', 1)
        masks = re.findall(r'C AND32 V 2 A C WORD32 N (\d+) A C WORD32 N (\d+)',term)
        if len(masks) != 1 or not term.endswith('A A E P A A C STEP V 1 V 0 C FALSE') or root in cubes:
            raise ValueError('unexpected native absence formula '+root)
        cubes[root] = tuple(map(int,masks[0]))
    if len(cubes) != 10:
        raise ValueError('missing original floating proof')
    return cubes


def receipt(spec):
    cubes = native_masks(CERT)
    files = proof_sources(['OriginalClosure.FloatingAudit'], extra=(
        HERE/'hol_bridge', *(HERE/'review'/('round'+str(i)) for i in (15,16,17))))
    files.update([CERT,HERE/AUDIT,HERE/'OriginalClosure/FloatingSupport.ml',
                  HERE/'hol_bridge/RegisterOutside.ml',HERE/'hol_bridge/PhysicalFormula.ml',
                  HERE/'hol_bridge/physical_emit.py',HERE/'floating_support_source.py',
                  HERE/'fp_control_source.py',HERE.parent/'fp/audit/arm-forms.tsv'])
    transcript = (HERE/AUDIT).read_text()
    for root in ('no_shared_step','full_form','in_union','raw_word_count','strict_separation','vector_separation'):
        if 'CHECKED OriginalClosure.FloatingAbsence.'+root+':' not in transcript:
            raise ValueError('missing Lean support audit '+root)
    native = json.loads((HERE/'evidence/native-floating-support.json').read_text())
    if (native['kernels'] != ['lean','hol'] or native['sha256'] != digest(CERT)
            or native['physical_roots'] != list(cubes) or native['revisions']['sb'] != spec['original_revisions']['s2n_bignum']
            or native['revisions']['hol'] != spec['original_revisions']['hol_light']):
        raise ValueError('original kernel receipt does not bind the ten imported terms')
    files.add(HERE/'evidence/native-floating-support.json')
    inventory = {}
    for filename, elf, sections in images(spec):
        sites = []
        for base, words in sections.items():
            for index, raw in enumerate(words):
                selected = [c for c,(mask,value) in cubes.items() if raw & mask == value]
                if len(selected) > 1:
                    raise ValueError('overlapping original floating masks')
                if selected:
                    sites.append([hex(base+4*index), f'{raw:08x}', selected[0]])
        inventory[filename] = {'elf': elf, 'source_words': sum(map(len,sections.values())), 'sites': sites}
    total = sum(len(im['sites']) for im in inventory.values())
    word_count = sum(1 << (32-mask.bit_count()) for mask,_ in cubes.values())
    if total != 508 or word_count != 958464 or sum(im['source_words'] for im in inventory.values()) != 1553:
        raise ValueError('incomplete physical floating-support inventory')
    if not any(pc=='0x400004' and raw=='1e6e1002' for pc,raw,_ in inventory['nu-fenv-strict.elf']['sites']):
        raise ValueError('strict ν first floating instruction changed')
    return {'original_revisions':spec['original_revisions'], 'archive_sha256':spec['authority']['sha256'],
            'roots': list(cubes), 'forms': list(FORMS), 'raw_words':word_count, 'encoding_diagrams':25,
            'physical_sites':total, 'images': inventory,
            'domain':'Arbitrary state, PC, flags, memory and events in the original s2n arm relation. '
                     'Four bytes at its PC satisfy the stated mask. Includes unallocated words in mask complements.',
            'sha256':{str(p.relative_to(HERE.parents[1])):digest(p) for p in sorted(files)},
            'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def replayed(out):
    native_masks(out/'original-kernels/floating-absence.cert')
    if (out/'OriginalClosure.FloatingAudit.log').read_bytes() != (HERE/AUDIT).read_bytes():
        raise ValueError('floating source coverage kernel audit changed')


def validate(spec,row):
    if row['id'] not in KEYS or row['status'] != 'PROVED_UNSUPPORTED' or row['evidence'] != RECORD:
        raise ValueError('incorrect original floating support status')
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('original floating form evidence changed')

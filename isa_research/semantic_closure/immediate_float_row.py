"""Bind the FMOV immediate source, full binary64 input domain and numerical caller."""
import json
from pathlib import Path

import hint_row
from fp_control_rows import proof_sources
from rounding_row import dependency_files
from workload_words import images

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KEY = 'G3.form.fmov_float_imm'
LOG = 'evidence/immediate-float-lean.txt'
RECORD = 'evidence/immediate-float.json'


def receipt(spec):
    mapped, sites, literals = {}, {}, set()
    for name, _, segments in images(spec):
        mapped[name] = sum(map(len, segments.values()))
        found = []
        for base, words in segments.items():
            for index, word in enumerate(words):
                if word & 0xff201fe0 != 0x1e201000:
                    continue
                if word & 0xffe01fe0 != 0x1e601000:
                    raise ValueError('additional immediate precision in '+name)
                found.append([hex(base+4*index),f'{word:08x}'])
                literals.add((word>>13)&255)
        sites[name] = found
    if sum(mapped.values()) != 1553 or {k:len(v) for k,v in sites.items() if v} != {'nu-fenv-strict.elf':48}:
        raise ValueError('unexpected immediate sites or executable mappings')
    roots = ['OriginalClosure.ImmediateFloat.'+name for name in
             ('source','formats','source_mask','class_mask','members','decode','packed_fields','all_double',
              'unique','exact_value','sites','physical_double','instruction','same_tick','replaces','result')]
    if any('CHECKED '+root+':' not in (HERE/LOG).read_text() for root in roots):
        raise ValueError('missing elaborated immediate theorem')
    paths = proof_sources(['OriginalClosure.ImmediateAudit'],(HERE/'review/round15',HERE/'review/round16'))
    paths.update(HERE/k for k in [LOG,'move_source.py','workload_words.py','fp_control_source.py','scalar_source.py',
                                  'immediate_mutation.py','fp/arm-source.json','vector_source.py'])
    paths.add(HERE.parent/'fp/audit/arm-forms.tsv')
    numerical = json.loads((HERE/'fp/evidence/replay.json').read_text())
    return dict(obligations=[KEY],roots=roots,mapped_words=mapped,physical_sites=sites,literals=sorted(literals),
                domain='All 256 binary64 immediates and 32 destinations, including every access trap, FPCR '
                       'and prior FPSR. Every FMOV immediate in the admitted workload is binary64. The '
                       'strict nu result comes from the machine run with source-backed literal writes.',
                remaining=['Full language adequacy','Half and single arithmetic outside the selected binaries'],
                authority_archives=[numerical['a64_archive_sha256'],numerical['sysreg_archive_sha256']],
                proof_files={p.relative_to(ROOT).as_posix():hint_row.digest(p) for p in sorted(paths)},
                numerical_sources=dependency_files(ROOT,numerical['task_replay']['checked_modules']),
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    if row['id'] != KEY or row['status'] != 'PROVED_REFINEMENT' or row['evidence'] != RECORD:
        raise ValueError('incorrect FMOV immediate target')
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('changed Arm literal or numerical source')

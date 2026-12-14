"""Verify the Arm DUP general-register source and its unique reached SIMD site."""
import json
from pathlib import Path

import hint_row
from fp_control_rows import proof_sources
from rounding_row import dependency_files
from workload_words import images

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
KEY = 'G3.form.dup_advsimd_gen'
LOG = 'evidence/dup-workload-lean.txt'
RECORD = 'evidence/dup-workload.json'


def receipt(spec):
    hits = {}
    counts = {}
    for image, _, segments in images(spec):
        counts[image] = sum(map(len, segments.values()))
        hits[image] = [[base + i*4, word] for base, words in segments.items()
                       for i, word in enumerate(words) if word & 0xbfe0fc00 == 0x0e000c00]
    if sum(counts.values()) != 1553 or {k:v for k,v in hits.items() if v} != {'fftw-strict.elf':[[0x210b8c,0x4e080d01]]}:
        raise ValueError('DUP site or six-ELF coverage changed')
    names = ('source_mask','geometry_eq','families','two_lanes','packed_fields','x64','filled_double',
             'double_result','old_alias_failure','raw_site','physical_site','locations','step_eq','amendment','polynomial')
    roots = ['OriginalClosure.Dup.' + name for name in names]
    log = (HERE/LOG).read_text()
    if any('CHECKED '+root+':' not in log for root in roots):
        raise ValueError('missing elaborated DUP theorem')
    fp = json.loads((HERE/'fp/evidence/replay.json').read_text())
    paths = proof_sources(['OriginalClosure.DupAudit'])
    paths.update(HERE/name for name in (LOG,'workload_words.py','move_source.py','dup_mutation.py',
                                        'vector_source.py','scalar_source.py','fp_control_source.py','fp/arm-source.json'))
    paths.add(HERE.parent/'fp/audit/arm-forms.tsv')
    return dict(obligations=[KEY], roots=roots, mapped_words=counts, physical=hits,
                domain='All admitted DUP instructions in the frozen binaries. Q=1 and imm5=8 or 24 '
                       'give two 64-bit lanes for every GPR and vector register. Geometry is classified '
                       'for every Q and imm5. The numerical endpoint changes only the fetched word at '
                       '0x210b8c under its alternative-fetch experiment.',
                remaining=['Source-language adequacy','other element widths outside the frozen workloads',
                           'memory effects of changing bytes that are read as data'],
                authority_archives=[fp['a64_archive_sha256'],fp['sysreg_archive_sha256']],
                proof_files={p.relative_to(ROOT).as_posix():hint_row.digest(p) for p in sorted(paths)},
                numerical_sources=dependency_files(ROOT,fp['task_replay']['checked_modules']),
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    if row['id'] != KEY or row['status'] != 'PROVED_REFINEMENT' or row['evidence'] != RECORD:
        raise ValueError('incorrect DUP target')
    if receipt(spec) != json.loads((HERE/RECORD).read_text()):
        raise ValueError('DUP source, physical census or theorem receipt changed')

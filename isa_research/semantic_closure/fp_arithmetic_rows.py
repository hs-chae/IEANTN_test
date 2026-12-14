"""Validate scoped scalar and two-lane Arm arithmetic against six frozen ELF mappings."""
import json
from pathlib import Path

import hint_row
import scalar_inventory
import vector_inventory
from fp_control_rows import proof_sources
from rounding_row import dependency_files

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
VECTOR = ('G3.form.fadd_advsimd', 'G3.form.fmul_advsimd_vec')
SCALAR = tuple('G3.form.'+name+'_float' for name in ('fadd','fsub','fmul','fdiv'))
KEYS = VECTOR + SCALAR
VECTOR_RECORD = 'evidence/vector-workload.json'
SCALAR_RECORD = 'evidence/scalar-workload.json'


def receipt(spec, vector):
    inventory = vector_inventory if vector else scalar_inventory
    if inventory.inventory(spec) != json.loads(inventory.RECORD.read_text()):
        raise ValueError('mismatch in executable ELF word coverage')
    if vector:
        group, audit, keys = 'Vector', 'OriginalClosure.VectorAudit', VECTOR
        names = ('half_masks','physical_image','physical_site','covers_precisions','two_lane_states',
                 'workload_closure','each_lane_inexact','returned','polynomial','native_polynomial')
        log = 'evidence/vector-workload-lean.txt'
        domain = ('All admitted vector FADD and FMUL instructions of the six frozen ELFs. Every matched site '
                  'uses two binary64 lanes, enabled SIMD and FPCR zero. Each step permits arbitrary initial '
                  'result bits and either modeled upper-write choice. All 4959 reached instructions satisfy '
                  'the frozen format/rounding invariant.')
    else:
        group, audit, keys = 'Scalar.Raw', 'OriginalClosure.ScalarRawAudit', SCALAR
        names = ('which_iff','decoded_fields','precision_masks','admitted_precision','actual_counts','erased_tag',
                 'nu_states','fft_states','nu_closure','vector_closure','strict_return','scheduled_write','vector_polynomial')
        log = 'evidence/scalar-workload-lean.txt'
        domain = ('Every scalar FADD, FSUB, FMUL and FDIV in the six frozen executable mappings. All 435 '
                  'physical sites have binary64 precision. The claimed callers run with enabled scalar FP and '
                  'FPCR zero. The proofs cover all their format/rounding invariants, every admitted upper-write '
                  'choice, failure as well as success in the partial numerical model, FPSR and returned data.')
    roots = ['OriginalClosure.'+group+'.'+name for name in names]
    checked_types = (HERE/log).read_text()
    if not all('CHECKED '+name+':' in checked_types for name in roots):
        raise ValueError('missing elaborated arithmetic theorem')
    fp = json.loads((HERE/'fp/evidence/replay.json').read_text())
    files = proof_sources([audit])
    files.update([HERE/log, inventory.RECORD, HERE/inventory.__file__, HERE/'workload_words.py',
                  HERE/'vector_source.py', HERE/'vector_mutations.py', HERE/'fp_control_source.py',
                  HERE/'scalar_source.py', HERE/'scalar_controls.py', HERE/'fp/arm-source.json', HERE/'fp/replay.py'])
    return dict(obligations=list(keys), roots=roots, domain=domain,
                authority_archives=[fp['a64_archive_sha256'],fp['sysreg_archive_sha256']],
                proof_files={p.relative_to(ROOT).as_posix(): hint_row.digest(p) for p in sorted(files)},
                numerical_sources=dependency_files(ROOT,fp['task_replay']['checked_modules']),
                remaining=['General ASL evaluation','Other FPCR settings and enabled exceptions'],
                replay='python3 isa_research/semantic_closure/verify.py --replay')


def validate(spec,row):
    if row['id'] not in KEYS or row['status'] != 'PROVED_REFINEMENT':
        raise ValueError('incorrect arithmetic obligation')
    vector = row['id'] in VECTOR
    path = VECTOR_RECORD if vector else SCALAR_RECORD
    if row['evidence'] != path or receipt(spec,vector) != json.loads((HERE/path).read_text()):
        raise ValueError('arithmetic source, exact theorem or physical workload changed')

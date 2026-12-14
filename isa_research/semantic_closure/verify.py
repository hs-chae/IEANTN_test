"""Reconstruct the frozen obligations and verify evidence. Exit 2 is an open gate."""
from collections import Counter
from pathlib import Path
import csv
import hashlib
import json
import os
import re
import subprocess
import sys

import floating_support_rows
import structure_partition_rows
import interleaved_rows
import structure_many_rows
import structure_one_rows
import structure_outside_rows
import immediate_float_row
import addressing_rows
import register_grid_rows
import dup_row
import fp_arithmetic_rows
import unscaled_rows
import narrow_writeback_rows
import writeback_rows
import fp_control_rows
import branch_families
import literal_memory_rows
import prefetch_rows
import memory_partition_rows
import memory_rows
import multiply_rows
import division_physical
import division_row
import rounding_row
import shared_rows
import return_row
import original_rows
import hint_row
import identity
import scope

HERE = Path(__file__).resolve().parent
FROZEN = '27a6c424'
OPEN = {'OPEN','IN_PROGRESS','BLOCKED'}
PROVED = {'VERIFIED_IDENTITY','PROVED_EQUIVALENCE','PROVED_REFINEMENT','PROVED_DISCREPANCY','PROVED_UNSUPPORTED'}


def identities(spec, row):
    if row['status']!='VERIFIED_IDENTITY' or row['evidence']!='evidence/identities.json':
        raise ValueError('incorrect identity receipt or claim type')
    recorded=json.loads((HERE/row['evidence']).read_text())
    if identity.check(spec)!=recorded:
        raise ValueError('source or workload identity receipt mismatch')


# A whole-row promotion requires a verifier for that particular frozen target.
# Partial theorem receipts are tracked separately so they cannot approve broader claims.
VALIDATORS = {'G0.identity': identities, dup_row.KEY: dup_row.validate,
              immediate_float_row.KEY: immediate_float_row.validate,
              **dict.fromkeys(floating_support_rows.KEYS, floating_support_rows.validate),
              **dict.fromkeys(structure_partition_rows.KEYS, structure_partition_rows.validate),
              **dict.fromkeys(interleaved_rows.KEYS, interleaved_rows.validate),
              **dict.fromkeys(structure_many_rows.KEYS, structure_many_rows.validate),
              **dict.fromkeys(structure_one_rows.KEYS, structure_one_rows.validate),
              **dict.fromkeys(structure_outside_rows.KEYS, structure_outside_rows.validate),
              **dict.fromkeys(addressing_rows.KEYS, addressing_rows.validate),
              **dict.fromkeys(register_grid_rows.KEYS, register_grid_rows.validate), hint_row.KEY: hint_row.validate,
              return_row.KEY: return_row.validate,
              division_row.KEY: division_row.validate, rounding_row.KEY: rounding_row.validate,
              **dict.fromkeys(division_physical.SITES, division_physical.validate),
              **dict.fromkeys(fp_arithmetic_rows.KEYS, fp_arithmetic_rows.validate),
              **dict.fromkeys(unscaled_rows.KEYS, unscaled_rows.validate),
              **dict.fromkeys(narrow_writeback_rows.KEYS, narrow_writeback_rows.validate),
              **dict.fromkeys(writeback_rows.KEYS, writeback_rows.validate),
              **dict.fromkeys(fp_control_rows.KEYS, fp_control_rows.validate),
              **dict.fromkeys(literal_memory_rows.KEYS, literal_memory_rows.validate),
              **dict.fromkeys(prefetch_rows.KEYS, prefetch_rows.validate),
              **dict.fromkeys(memory_partition_rows.KEYS, memory_partition_rows.validate),
              **dict.fromkeys(memory_rows.KEYS, memory_rows.validate),
              **dict.fromkeys(branch_families.KEYS, branch_families.validate),
              **dict.fromkeys(multiply_rows.KEYS, multiply_rows.validate),
              **dict.fromkeys(shared_rows.CLAIMS, shared_rows.validate),
              **dict.fromkeys(original_rows.KINDS, original_rows.validate)}


def partial_evidence(locator):
    filename,sep,symbol=locator.partition('#')
    file=(HERE/filename).resolve()
    if HERE not in file.parents or not file.is_file():
        raise ValueError(f'missing evidence file {locator}')
    if sep:
        if file.suffix!='.lean' or not re.fullmatch(r"[\w.']+",symbol):
            raise ValueError(f'invalid Lean declaration reference {locator}')
        # Navigation check only. Whole-row proof validators must resolve the elaborated
        # declaration in the kernel and verify its type and proof-value dependencies.
        declarations=re.findall(r"^\s*(?:(?:private|protected|noncomputable) )*(?:theorem|lemma|def|abbrev|structure|inductive)\s+([\w.']+)",
                                file.read_text(),re.M)
        if symbol not in declarations:
            raise ValueError(f'absent declaration {locator}')


def check():
    frozen=json.loads(subprocess.check_output(
        ['git','show',f'{FROZEN}:isa_research/semantic_closure/SCOPE.json'],cwd=HERE))
    spec=json.loads((HERE/'SCOPE.json').read_text())
    if spec!=json.loads(json.dumps(scope.make())) or spec!=frozen:
        raise ValueError('scope differs from the source inventory or its original committed freeze')
    with (HERE/'obligations.csv').open() as file:
        rows=list(csv.DictReader(file))
    required=spec['obligations']
    if len(rows)!=len(required) or {r['id'] for r in rows}!=required.keys():
        raise ValueError('duplicate, omitted, or unknown original obligation')
    remaining=Counter()
    if {r['gate'] for r in required.values()}!=set(scope.GATES):
        raise ValueError('a required gate is absent')
    for row in rows:
        key,status=row['id'],row['status']
        if not row['owner'] or status not in OPEN|PROVED:
            raise ValueError(f'invalid owner or status at {key}')
        if status in PROVED:
            if key not in VALIDATORS:
                raise ValueError(f'{key} has no registered whole-row proof validator')
            VALIDATORS[key](spec,row)
        else:
            if not row['remaining']:
                raise ValueError(f'missing open remainder at {key}')
            if status=='IN_PROGRESS':
                for evidence in row['evidence'].split('|'):
                    partial_evidence(evidence)
            remaining[required[key]['gate']]+=1
    return remaining


def reviewed_tree(repository, audited, approval):
    if not re.fullmatch(r'[a-f0-9]{40}', audited):
        raise ValueError('invalid reviewed source commit')
    # The theorem roots import original project files outside this subdirectory.
    # A review may be recorded in a single follow-up commit to the audited tree.
    subprocess.run(['git','merge-base','--is-ancestor',audited,'HEAD'],cwd=repository,check=True)
    subprocess.run(['git','diff','--quiet',audited,'HEAD','--','.',
                    f':(top,exclude){approval}'],cwd=repository,check=True)
    subprocess.run(['git','diff','--quiet','HEAD','--','.'],cwd=repository,check=True)
    others=subprocess.check_output(['git','ls-files','--others','--exclude-standard','-z'],cwd=repository)
    if others:
        raise ValueError('untracked files in the final source tree')


def validate_final_review():
    repository=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=HERE,text=True).strip())
    file=HERE/'review/final-approval.json'
    record=json.loads(file.read_text())
    reviewed_tree(repository, record['audited_source_commit'], file.relative_to(repository).as_posix())
    if not record['reviewer'] or set(record['accepted_gates'])!=set(scope.GATES):
        raise ValueError('missing independent review of the exact integrated gates')


def main(args):
    if args not in ([],['--replay']):
        raise ValueError('usage: verify.py [--replay]')
    remaining=check()
    if args or not remaining:
        subprocess.run(['bash',str(HERE/'replay.sh')],check=True)
    if remaining:
        print('INCOMPLETE. Unresolved obligations by gate: '+
              ', '.join(f'{k} {remaining[k]}' for k in sorted(scope.GATES)))
        return 2
    validate_final_review()
    print('Validated all frozen obligations, integrated replay and independent gate review.')
    return 0


if __name__=='__main__':
    try:
        sys.exit(main(sys.argv[1:]))
    except (OSError,ValueError,KeyError,subprocess.SubprocessError) as err:
        print(f'invalid evidence: {err}',file=sys.stderr)
        sys.exit(1)

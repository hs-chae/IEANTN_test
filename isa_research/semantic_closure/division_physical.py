"""Regenerate the two Lean inputs consumed by the original HOL EQ_MP check."""
import argparse
import contextlib
import io
import json

import division_row
import hint_row
from pathlib import Path

from hol_bridge.physical_emit import emit

HERE = Path(__file__).resolve().parent
CERT = HERE/'LCMClosure/udiv-formula.cert'


def generated(cert, literal):
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        emit(cert, literal, 'LCMClosure.DivisionTokens')
    return out.getvalue().encode()


def check(replayed):
    if replayed.read_bytes()!=CERT.read_bytes():
        raise ValueError('original division conclusion changed')
    for name, literal in [('DivisionTokens',True),('DivisionTerms',False)]:
        if (HERE/'LCMClosure'/(name+'.lean')).read_bytes()!=generated(replayed,literal):
            raise ValueError('typed division term differs from its native conclusion')


SITES={'G5.site.0x40003c':(0x9ac2096b,11,2,11),
       'G5.site.0x400054':(0x9acc096d,11,12,13),
       'G5.site.0x400064':(0x9acc096d,11,12,13)}
RECORD='evidence/physical-division-sites.json'


def receipt(spec):
    check(CERT)
    prior=HERE/division_row.RECORD
    if division_row.receipt(spec)!=json.loads(prior.read_text()):
        raise ValueError('division support complement differs from its verified native proof')
    table={r['virtual_address']:r for r in hint_row.records(HERE.parent/'fresh/audit/words.csv')}
    rows={}
    for key,(raw,n,m,d) in SITES.items():
        address=key.split('.')[-1]
        result=table[address]
        if ((raw & 0xffe0fc00)!=0x9ac00800 or raw != 0x9ac00800+(m<<16)+(n<<5)+d or
                result['elf_word']!=hex(raw) or result['normalized_instruction']!=f'.udiv {d} {n} {m}' or
                result['xml_basename']!='udiv'):
            raise ValueError('mismatched original division operands at '+address)
        rows[key]=result
    files=['LCMClosure/'+name for name in ['ArchitecturalQuotient.lean','CheckedDivision.lean','PhysicalDivision.ml',
           'PhysicalDivision.lean','DivisionTokens.lean','DivisionTerms.lean','udiv-formula.cert',
           'DivisionHandoff.lean','DivisionSitesAudit.lean','DivisionMachine.lean','DivisionDecoder.lean']]
    files+=['hol_bridge/Division.ml','hol_bridge/PhysicalLanguage.lean','hol_bridge/PhysicalFormula.ml',
            'hol_bridge/physical_emit.py',division_row.RECORD,'evidence/physical-division-lean.txt']
    return {'original_revisions':spec['original_revisions'],'workload_sites':rows,'family_words':32**3,
            'native_theorems':['CLOSURE_DIV_PHYSICAL_STUCK','CLOSURE_UDIV_MASK32','CLOSURE_XUDIV_PHYSICAL_NONE'],
            'sha256':{f:hint_row.digest(HERE/f) for f in files},
            'replay':'python3 isa_research/semantic_closure/verify.py --replay'}


def validate(spec,row):
    if (row['status']!='PROVED_UNSUPPORTED' or row['evidence']!=RECORD or
            receipt(spec)!=json.loads((HERE/RECORD).read_text())):
        raise ValueError('physical division site evidence differs at '+row['id'])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('replayed',type=Path)
    check(parser.parse_args().replayed)

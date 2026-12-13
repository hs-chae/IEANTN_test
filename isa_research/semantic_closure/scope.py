"""Freeze semantic obligations from the existing immutable source inventories, before verdicts."""
from pathlib import Path
import csv
import hashlib
import io
import json
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
BASE = '9560daeb4961d7f572fa69fa0a44619130ed7b65'
SOURCES = [
    'isa_research/interface/primecover.json', 'isa_research/interface/export.json',
    'isa_research/interface/application-matrix.csv', 'isa_research/fresh/audit/words.csv',
    'binary_lcm/asl/coverage.csv', 'binary_lcm/asl/source/source-lock.json',
    'isa_research/fp/audit/arm-forms.tsv', 'isa_research/fp/audit/strict-inventory.tsv',
    'isa_research/fp/audit/scalar-coverage.tsv', 'isa_research/fp/audit/fft-strict-coverage.tsv',
    'isa_research/fp_comparison/words.tsv', 'isa_research/broad/data/dm-patterns.csv',
    'isa_research/broad/data/sb-patterns.csv', 'isa_research/broad/data/xml-patterns.csv',
    'isa_research/broad/data/dispatch-partition.csv', 'isa_research/census/results/counts.tsv',
    'isa_research/census/results/joint.tsv', 'isa_research/hol/action_witnesses.json',
    'isa_research/hol/inventory.json', 'isa_research/census/results/joint.json']
GATES = {
    'G0': ('integration', 'Exact pins, artifacts, all selected language constructs and helper dependencies; domains independent of agreement.'),
    'G1': ('closure_asl', 'All consumed syntax, parsing, transformation, dispatch, typing, helper binding and effects of the ASL0 evaluator agree with the independently grounded language rules.'),
    'G2': ('integration', 'The integer, memory, control, state and exception semantics agree with the selected reference on all declared operand and feature partitions.'),
    'G3': ('closure_fp', 'All admitted FP operations, flags and traps implement independently specified Arm FP. Every actual reference execution stays in the admitted fragment.'),
    'G4': ('closure_hol', 'Native proof and definition transport preserves types, terms, rules and architectural interpretation between both original kernels.'),
    'G5': ('integration', 'Both directions of represented-state and allowed-outcome coverage or an explicit justified refinement for each three-model overlap.'),
    'G6': ('integration', 'Complete classification of decoded/unsupported and operational domains for the two original models, independently of the applications.'),
    'G7': ('integration', 'First return or actual boundary and returned numerical results descend from the new reference execution for every valid caller of each application.'),
    'G8': ('review', 'Independent source/semantic audit, proof ancestry, checked mutations and replay of the integrated revision.')}
DETAILS = {
    'G0': 'identity;helper-closure;three-domains',
    'G1':'source-bytes;parser;expressions;statements;bindings;static-types;conversion;calls;early-return;exception;effects;legacy-version;helper-linking',
    'G2':'raw-decode;register-coverage;integer-alu;conditional-branch;memory-all-addresses;permission-complement;faults',
    'G3':'decode;unpack;rounding;add;subtract;multiply;divide;compare;conversion;vector-lanes;sticky-flags;exceptional-complement;reference-invariant',
    'G4':'original-definition-binding;proof-transport;representation-soundness;interpretation;native-replay',
    'G5':'state-totality;state-update;load-store-events;faults;overlap;divergence;common-abstraction;complement',
    'G6':'raw-domain-theorem;transition-partition;original-nondeterminism;domain-complement',
    'G7':'LCM;scalar-FFTW-procedure;scalar-FFTW-entry;vector-FFTW-body;folded-FFTW;strict-nu;folded-nu;returned-math',
    'G8':'identity-census;structural-negative-controls;ancestry;replay;independent-audit'}

def make():
    source = {p: subprocess.check_output(['git','show',f'{BASE}:{p}'],cwd=ROOT) for p in SOURCES}
    def rows(path, sep=','):
        return csv.DictReader(io.StringIO(source[path].decode()), delimiter=sep)
    scope = {'version':1,'baseline':BASE,'original_revisions':json.loads(source[SOURCES[0]])['revisions'],
       'authority':json.loads(source[SOURCES[0]])['arm'],
       'sources':{p:hashlib.sha256(b).hexdigest() for p,b in source.items()},
       'domains':{'normative-workload':'All instructions and helper constructs in the six registered ELF images, including arithmetic and platform complements. The two scalar FFTW boundaries are separate.',
        'three-model':'Each encoding/feature/operand subdomain representable by all three original implementations. Membership is determined from their decoders and action dispatches, independently of outcome agreement. Record one-sided and exceptional complements.',
        'original-union':'Every 32-bit word and every transition admitted by the pinned original decoders, evaluated against the complete byte memory and the stated projections. The native census establishes baseline counts; structural classifications require theorem evidence.'},
       'observations': ['PC','X0–X30','SP','NZCV','V0–V31','all byte addresses','permissions and fault/status','events','FPCR/FPSR','first return, nondeterministic successors and divergence'],
       'gates':GATES,'artifacts':json.loads(source[SOURCES[1]])['float_binaries'],
       'integer_artifact':json.loads(source[SOURCES[0]])['artifact'],
       'obligations':{}}
    obligations=scope['obligations']
    def add(key,gate,loc,domain,target=None):
        if key in obligations:raise ValueError(key)
        obligations[key]={'gate':gate,'source':loc,'domain':domain,'target':target or GATES[gate][1]}
    for g in GATES:
        for k in DETAILS[g].split(';'):
            add(g+'.'+k,g,'Gate '+g,k)
    for x in rows(SOURCES[4]):
        add('G2.site.'+x['site'],'G2',SOURCES[4]+'#'+x['site'],x['arm_encoding']+' '+x['field_values'])
    for x in rows(SOURCES[6],'\t'):
        add('G3.form.'+x['form'],'G3',SOURCES[6]+'#'+x['form'],x['form']+'; including data, control and exception branches that the selected binaries exercise')
    for path,tag,key in [(SOURCES[11],'dm','id'),(SOURCES[12],'sb','id')]:
        for x in rows(path):
            add('G6.'+x[key]+'.'+x['mask']+'.'+x['value'],'G6',path+'#'+x[key],x['mask']+'/'+x['value']+' '+x['source_or_action'])
    for x in rows(SOURCES[14]):
        pair=x['dm_outer']+'.'+x['sb_outer']
        add('G6.pair.'+pair,'G6',SOURCES[14]+'#'+pair,'Raw outer dispatch cell of '+x['words']+' words; classify both-sided, one-sided and empty decoder outcomes, then all successors.')
    for x in json.loads(source[SOURCES[17]]):
        for act in x['witness_by_action']:
            add(f"G6.action.{x['arm']}.{act}",'G6',SOURCES[17]+'#'+str(x['arm']),act+' and all of its valuations in the original HOL branch')
    for x in rows(SOURCES[3]):
        add('G5.site.'+x['virtual_address'],'G5',SOURCES[3]+'#'+x['virtual_address'],x['normalized_instruction']+'; all admissible states, including the original unsupported complement')
    for x in rows(SOURCES[6],'\t'):
        add('G5.form.'+x['form'],'G5',SOURCES[6]+'#'+x['form'],x['form']+'; determine overlap of the independent and both original actions and classify the complement')
    return scope

if __name__=='__main__':
    print(json.dumps(make(),sort_keys=True,indent=2,ensure_ascii=False))

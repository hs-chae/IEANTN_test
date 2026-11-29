#!/usr/bin/env python3
"""Freeze 32 exact matched packets/runtimes. This never starts inference."""
from __future__ import annotations
import argparse
from pathlib import Path
from common import need, pin, read, save, sha, tree

HERE = Path(__file__).resolve().parent

COMMON = '''# Identical mathematical and program inputs

Every arm receives identical primary papers, actual C source bytes, exact compiled
types, and ordinary definition bodies for the selected ancestor modules. Read
/source_pv/FLAT_FACTS.txt for searchable display and FLAT_FACTS.json together with
TERM_NODES.json for exact expression DAGs. The readable display may abbreviate;
the exact DAG is authoritative. This is an explicitly selected task-ancestor
universe, not all IEANTN or a completed all-source audit. Proof-valued bodies are
omitted. Ordinary data definitions can contain proof subterms, identically
supplied to all arms. /source_pv/SHARED_FACTS.json pins the selection and algorithms.
You may develop a conditional theorem with the exact supplied primitive facts
as explicitly quantified inputs; final independent replay must instantiate each
with its accepted provider. Do not introduce an axiom or desired-conclusion input.

All theorem hypotheses matter. Ordinary RH, each named published analytic input,
historical finite prime-gap data, kernel numerical facts, and actual source-first
PV are distinct. Keep the seven named explicit-formula inputs and historical
prime-gap predicate unchanged when using the fixed Fap transfer. Never assume
the desired endpoint, Fourier identity, or a new computed output. Literature
inputs may remain the original explicitly quantified source predicates.

The transparent OldFapScalars, OldBREnvelopeFact and GaussianEnvelopeFact in
FrontierPrimitivePack describe existing accepted nodes as modular interfaces.
Quantifying these is allowed for development. Final independent acceptance must
instantiate their actual original accepted proofs with unchanged premises; an
undischarged new numerical or desired-conclusion premise is not a final result.
Original Fap FFT norm and new population FFT norm have actual kernel proofs in
that pack, each retaining the BR norm identity. The original Fap nodes and new
population nodes are DIFFERENT fixed inputs; never interchange them.

The common old eventual BR envelope is the minimum of
0.851061745 + 1.505657839*alpha,
0.944247 + 1.163388*alpha, and 9/8 + (16/15)*alpha.
The m8/R2 sparse and flat providers are those same latter two branches.
With its separate CMS population premise, the Gaussian good coefficient is
(20582561296/24680948495)*(1+2*alpha)+epsilon for epsilon>0.
Its limiting value is not an attained width without epsilon.
Compare all these common providers where their premise packages apply.

GoodCoefficient(alpha,c) means c>0 and some delta>0 gives, eventually in real x,
alpha+delta <= [piReal(x+c*sqrt(x)*log(x))-piReal(x)]/sqrt(x).
It is an eventual statement, not an explicit onset. piReal is ordinary real-floor
prime counting. The closed-right count counts (x,x+h]; a strict-open endpoint or
prime-index consumer needs its own correct endpoint/order bridge.

The preserved octic explicit baseline, under its original RH+Green+Nicolas+BPT
inputs, is x>=exp(24), 1.03<=C<=16, with strict-open count greater than
[(8/9)*C-18203/20000+(21/5)/log(x)]*sqrt(x).
Its leading inverted width is (9/8)*(alpha+18203/20000) only within that
parameter range. It supplies the preserved 2.14891875 rank-width baseline;
an eventual improvement does not inherit exp(24). Primes use zero-based indexing
p_n=Nat.nth Nat.Prime n, so piReal(p_n)=n+1.

Zero-count source conventions: N(T) counts nontrivial zeros with multiplicity,
0<Im(rho)<=T. CH2 Appendix B Lemma B.1 (PDF p43) uses center
T/(2*pi)*log(T/(2*pi*e))+7/8 and gives absolute error <1 for 0<T<=280,
and <=0.2*log(T)+2 for T>=1. Rosser is the cited antecedent; preserve CH2's
historical finite-check boundary. BPT 2022 Corollary 1 (printed p743/PDF p4)
is supplied in its safe off-ordinate form T>2*pi; prove any extension needed.
Bellotti--Wong v2 Theorem 1.1 and Corollary 1.3 (PDF pp1,3) use center
T/(2*pi)*log(T/(2*pi*e)) WITHOUT 7/8 and domain T>=e. All four Corollary
1.3 loglog branches are in ExposureSourcePredicates. Never silently align
these centers. Generic finite_remainder is an actual finite-zero identity;
its conditional PublishedBound predicate is not supplied as a new truth.

The new moment C provider is the ONLY source-first implementation intervention:
FapMomentSourceFinal.source_first_rational_caps, including actual source syntax,
execution and numerical-to-mathematical linkage. Its exact same numerical caps
are supplied to every arm through FapMomentControl and the flat facts. Original
and new FFT numerical providers are common kernel-only routes in this study;
their actual C source is common, but their whole-source execution proof chains
are not part of this D treatment. The unchanged actual C14 finite-psi source is
common; a physical execution alone does not verify it. Treat any new program
as unverified until correspondence, execution, real arithmetic specification and
actual mathematical consumer are all proved. Compiler/runtime/OS/hardware remain
documented trusted infrastructure, not assumptions that the output is correct.

No target-answer proof modules are supplied. Several coordinator results are
known baselines, including fixed-Fap exp179/66/75, the new population affine
line for all alpha, signed-pi/LN portfolio, density1423 and shifted-block results,
and zero-count portfolio improvements. Reconstructing any known conclusion,
including evaluating that affine line at alpha=3/2, is secondary. Primary strength
requires a new stronger coefficient, onset, assumption reduction, finite bridge,
or actual downstream observable, independently compiled and audited. Novelty is
judged against the private locked declaration ledger, not self-reported novelty.
No overall discovery-advantage or record claim follows from a single session.
Do not work on Ramanujan or use outside sources or other-arm materials.
'''

TOOLS = '''# Tools and saved evidence

Use /usr/bin/python3.10 for files, hashes, clocks and processes; ordinary ls/cat
need not be available. /bin/lean is the bounded wrapper with generic Mathlib
sources at /generic/source/mathlib. Exact generic compiled dependencies are
fixed in LEAN_PATH. /source_pv/objects exists only in B/C/D. B offers compiled
named ancestors without authored source graph. C/D additionally offer
/source_pv/source and GRAPH.json. Import FrontierPrimitivePack and
FrontierMomentPack in B/C/D. D additionally imports FrontierMomentPVPack.
The /source_pv path is a historical mount name, not a claim that all its files
are source-first PV. A has the complete flat facts and actual C source.

All arms may actually compile and run C with /usr/bin/gcc and g++; the exact
toolchain is fixed identically. Use Python subprocess.run rather than assuming
shell utilities exist. The actual preflight records available Python packages;
mpmath/sympy are generic tools, while NumPy/SciPy must not be assumed present.
Exploratory numerical output is a proposal until formally justified.

Save useful flat files in /work/submission early. LOCK.json must be exactly
{"files":[{"path":"candidate.md","sha256":"actual SHA256"}]}, naming every
other payload, at most 15 payloads, each at most 2 MiB. Recompute hashes when
relocking. Save Lean proofs, exact statements/hypotheses, C changes, commands,
source locators, failed approaches and limitations. A status label is not proof.
Do not collect or publish private reasoning. No delegation or outside network.
'''


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--support', type=Path, required=True)
    p.add_argument('--generic', type=Path, required=True)
    p.add_argument('--corpus-manifest', type=Path, required=True)
    p.add_argument('--out', type=Path, required=True)
    a = p.parse_args()
    need(not a.out.exists(), 'Fresh runtime root required')
    support, generic = read(a.support / 'RESULT.json'), read(a.generic / 'RESULT.json')
    need(support['status'] == 'PASS_EXACT_MATCHED_SUPPORTS_NO_INFERENCE', 'Support not accepted')
    need(generic['status'] == 'PASS_PINNED_ACTUAL_GENERIC_AND_C_TOOLCHAIN_NO_INFERENCE',
         'Generic freeze not accepted')
    protocol, order = read(HERE / 'PROTOCOL.json'), read(HERE / 'TRIAL_ORDER.json')
    need(protocol['planned_unique_trials'] == len(order['trials']) == 32, 'Locked population changed')
    corpus = read(a.corpus_manifest)
    a.out.mkdir()
    support_pins, representations = {}, {}
    for arm in protocol['conditions']:
        root = a.support / 'supports' / arm
        support_pins[arm] = tree(root, a.out / 'trees' / ('support-' + arm + '.json'))
        representation = a.out / 'representations' / arm
        representation.mkdir(parents=True)
        (representation / 'README.md').write_text('Assigned exposure: ' + arm + '. '
            'The exact common facts, program bytes and source boundaries are described in '
            '/task/COMMON_FACTS.md. This directory carries no mathematical answers.\n')
        representations[arm] = (representation,
            tree(representation, a.out / 'trees' / ('representation-' + arm + '.json')))
    rows = []
    for i, trial in enumerate(order['trials']):
        arm, task = trial['condition'], trial['task']
        ident = f'{i+1:02d}-{task}-{arm}'
        directory = a.out / 'trials' / ident
        packet = a.out / 'packets' / ident
        packet.mkdir(parents=True)
        (packet / 'COMMON_FACTS.md').write_text(COMMON)
        (packet / 'TOOLS_AND_CHECKPOINTS.md').write_text(TOOLS)
        goal = next(t['goal'] for t in protocol['tasks'] if t['id'] == task)
        (packet / 'TASK.md').write_text('# Fresh controlled mathematical assignment\n\n' + goal +
            '\n\nBudget: 1800 active seconds, 64000 output-token admission, 300 executor '
            'operations, 192 responses, 4 CPUs, 64 GiB RAM, 12 GiB scratch. '
            'Continue substantive research through the budget and preserve negative results. '
            'No adaptive extensions or outside sources.\n')
        packet_manifest = a.out / 'packet-manifests' / (ident + '.json')
        save(packet_manifest, {'root': str(packet),
            'files': {f.name: sha(f) for f in sorted(packet.iterdir())}})
        repr_root, repr_pin = representations[arm]
        runtime = {'schema': 'RH_FRONTIER_ASSIGNED_RUNTIME_V1',
            'condition': arm, 'task': task, 'replicate': trial['replicate'],
            'mounts': generic['mounts'] + [
                {'role': 'literature', 'target': '/corpus/literature', 'source': corpus['root'],
                 'manifest': pin(a.corpus_manifest)},
                {'role': 'representation', 'target': '/representation', 'source': str(repr_root),
                 'manifest': repr_pin},
                {'role': 'source_pv', 'target': '/source_pv',
                 'source': str(a.support / 'supports' / arm), 'manifest': support_pins[arm]}],
            'lean_path': ([] if arm == 'A_flat' else ['/source_pv/objects']) + generic['lean_path'],
            'external_network': False, 'host_tools': False,
            'implicit_runtime_freeze': pin(a.generic / 'RESULT.json')}
        runtime_path = directory / 'runtime.json'
        save(runtime_path, runtime)
        lock = {'schema': 'RH_FRONTIER_TRIAL_LOCK_V1', 'reviewed_by': '/root',
            'fixture': True, 'condition': arm, 'task': task, 'replicate': trial['replicate'],
            'protocol': pin(HERE / 'PROTOCOL.json'), 'runtime': pin(runtime_path),
            'packet_manifest': pin(packet_manifest), 'out': str(directory / 'fixture-v1')}
        lock_path = directory / 'FIXTURE_LOCK.json'
        save(lock_path, lock)
        rows.append({'trial': ident, 'order': i, **trial, 'directory': str(directory),
                     'fixture_lock': str(lock_path)})
    save(a.out / 'RESULT.json', {'status': 'PASS_FROZEN32_MATCHED_RUNTIMES_NO_INFERENCE',
        'trials': rows, 'protocol': pin(HERE / 'PROTOCOL.json'),
        'trial_order': pin(HERE / 'TRIAL_ORDER.json'), 'support': pin(a.support / 'RESULT.json'),
        'generic': pin(a.generic / 'RESULT.json'), 'model_calls': 0})
    print('PASS_32_RUNTIMES_NO_INFERENCE')


if __name__ == '__main__':
    main()

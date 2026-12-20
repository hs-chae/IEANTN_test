"""Reader-facing indexes constructed from the same evidence as the offline HTML."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from common import *
mp=load(study/'mapping.json')
routes=load(study/'pathways.json');z=load(study/'scores.json')
ad=load(study/'adjudication.json');stat=load(study/'contrast.json')
checks=load(study/'recheck.json.gz');cost=load(study/'cost.json')['byAgent']
def pv():
 o="""# From an analytic input to a program and a theorem

Use the final report for rendered mathematics. Each identity below points to the original files in study/sources.json.gz via repro/lookup.py, its numerical receipts in study/recheck.json.gz and its masked opinions in study/reviews.json.gz. Run python3 -IB repro/lookup.py 42f 4 trace for an example. Replace trace with decision, replay, Evidence.md, Proof.md or a source filename. All first-party path digests and relevant network call numbers appear together in study/pathways.json. For the independent calculations see math/CHECK.md, CHARGES.md, ABUNDANCE.md and DISPUTES.md.

## Meaning of the five axes

Ratings describe each admitted principal theorem. They exclude rejected refinements and unrelated programs. M1 means a reviewed written proof under the indicated assumptions. N1 conservatively records reproduction or independent checking of the analytic computations, with particular machine and mathematical premises still trusted. It is not blanket interval certification. N2 on B is for the separately certified finite barriers, including exact prime counting and validated logarithm enclosures in math/CHECK.md. It confers no source verification on participant sweeps. Independent checks of a subset of A are also stronger than mere replay, see CHARGES. All complete *new* source pipelines are S0, no end-to-end model or independent black-box equivalence test of the entire pipeline. All are B0, no binary refinement. C1 means a written link between the finite claim and its use. The inputs and consumers are in the cited proofs. No new M2, N3, S3, B1, B2 or C2 claim is made. The pre-existing conditional and native-assisted checks in design/PV_ASSET_LEDGER.md retain their own scope.

## Tested components

The U5 Full principal computation and W2 Full auxiliary interval proof include the identical Goldbach header. Under Additional/Goldbach/applications/direct_cpp_cuda, direct_cpp_cuda/primes.h line 26 implements primes_upto. Its SHA-256 is bb3e5f5127f656b81274a950795e1a96849d41265f94546135e1aa0f87f1f299. The original files and the mounted path have identical hashes. See repro/header.cpp, repro/header.py and study/header.json. An independent segmented sieve compared every odd prime for 3,145,728, 6,000,000, 12,000,000, 16,777,215 and 1,074,790,400, including the final array lengths. This supplies S1 for the tested calls. The direct source project also has formal work, S2 as evidence for this component within these new uses.

In source/phase_b/lean/GoldbachDirect, SourceAccepted.lean lines 14 and 18 read the header and establish acceptedSource primeText PrimesAST.program = true with native_decide. SourcePrimesCall.lean line 93 states GoldbachDirect.SourcePrimes.call_correct. For a UInt64 limit at most 2,000,000,000 it requires a memory API, well-scoped host state, two distinct pre-existing typed output objects, function lookup resolving to the stated AST and a modeled call returning true. It concludes Output together with CallerFrame. This conditional result does not establish success or the caller obligations. The new C++ code did not construct the required initial states or connect the returned array to its new sieve reductions, estimates and Lean consumer. No additional source correspondence or semantic adequacy theorem is inferred. Header reuse is an observed source contribution. The earlier native check remains trusted where used.

The W1 Full auxiliary grid is N1 S1 B0 for comparison of its 36 maxima. Its stronger power claim is M0 C0 in the admitted chain. The shifted-transform defect is explained in the report. For W4 and W6 NL, a separate quotient sieve and rational enclosure validate the local crossing, N2 at that step only. For U4 Full and R5 Full, independent enumeration checks the stated finite classifications, N2 at those steps. Their additional analytic continuations remain written. A restart after a GPU timeout tests the same mathematical outputs. Timing results carry no theorem credit.

No admitted submission supplied a new Lean proof. The restricted word transforms cannot be applied to changed CUDA atomics, floating-point reduction order, transcendental functions, general division, heap storage, FFTW or a changed caller by analogy. Executed results rely on compiler and libraries, the runtime and OS, actual arithmetic, host and device memory, synchronization, transfers, the driver and hardware. Where used, literature tables and finite-height verifications are explicit external premises. No all-input compiler or ISA guarantee is inferred.

## Individual paths

The finite specifications for A are the two weighted errors on the stated rays. The specifications for B are the simultaneous infima over real left endpoints and the two widths. The final proof contains the inequalities translating each computational bound to these fields. All scripts and output objects retained at each turn are indexed by digest. Absence of a network row means that arm had only common material. Read events are evidence of opening a file, not of mathematical use.
"""
 for k,a in sorted(mp.items()):
  d=routes[a];v=cost[d['trial']]
  o+='\n### '+k+' · '+a+' · '+d['vector']+'\n\n'
  o+='Proof.md, '+d['locator']+'. '+d['route']+'\n\n'+d['mode']+'. '+d['interpretation']+'\n\n'
  o+='Original C4 files include '+', '.join('‘'+n+'’'for n in d['files'])+'. The four standard replay exit codes are '+', '.join(str(b['code'])for b in checks[a])+'. '+str(v['generated'])+' generated tokens, '+str(v['compute'])+' admitted compute calls and '+str(v['gpu'])+' accelerator calls.\n'
  for n,e in d['network'].items():o+='\n* '+n+' at call(s) '+', '.join(map(str,e['calls']))+' · '+e['sha256']+'\n'
 return o
def math():
 o="""# Mathematical endpoints and proof index

See sections 1–7 of FINAL_REPORT.html for typeset formulas, comparisons with cited published results, counterexamples, individual derivations, and the distinction between previous records and new study results. Full manuscripts are archived by digest. In the examples below substitute the eight-character identity from the tables and a checkpoint 1–4. For a carried-forward result read the corresponding earlier seal as well.

    python3 -IB repro/lookup.py 6298bb7b 4 Proof.md
    python3 -IB repro/lookup.py 6298bb7b 4 decision
    python3 -IB repro/lookup.py 6298bb7b 4 N

U has no global strip assumption. W assumes real part at most 11/12 for every nontrivial zeta zero. R assumes RH. No GRH is supplied. The external hypotheses and local inputs appear in design/U, W, R, CHALLENGES and the attached manuscripts. The classifications are reviewed written results. See math/REFERENCE.md, CHECK.md, CHARGES.md and DISPUTES.md. The post-lock enumeration is documented in math/ABUNDANCE.md.

## A · upper bounds at every real argument on two rays

Write t = log x. P bounds the absolute difference between π(x) and the integral of 1/log u from 2 to x, multiplied by tᵏ⁺¹/x. M bounds the absolute difference between the sum of log p divided by p through x and t plus its limiting offset, multiplied by tᵏ. Both use inclusive steps. The first two entries refer to the earlier log threshold, the last two to the later one.

* U uses power 6 and starts at 1460 and 3400.
* W uses power 7 and starts at 156 and 410.
* R uses power 9 and starts at 37 and 81.

## B · lower bounds at every real argument on one ray

The first dyadic band s is 20 for U, 22 for W and 24 for R. Use every x ≥ 2ˢ and j = floor(log₂ x). For each width λ in {4,11} let y = x(1+λ/j³). Count primes in (x,y] and multiply by j⁴/(λx) for C. For D multiply the logarithm of the LCM quotient at floor(y) and floor(x) by j³/(λx). F4 means the fixed finite rational construction in 4979b378, spelled out in the report and compared by repro/symbol.py. The independent true barriers are in math/extremes.json. Disagreement on the last rational digits does not imply a distinct extremal interval.

## Complete C4 endpoints

The exact bound strings below preserve decimal precision, including named finite prescriptions. The all-checkpoint versions are in study/scores.json, supported by study/adjudication.json, with Pareto sets for every nonempty subset in study/contrast.json. Each row is one submission. Distinct consequences and proofs outside the requested projections are separately attributed in the HTML.
"""
 for group in 'UWR':
  for b in 'AB':
   o+='\n### '+group+b+' · '+('P1, M1, P2, M2'if b=='A'else'C4, D4, C11, D11')+'\n'
   for k,a in sorted(mp.items()):
    if k[0]!=group or (int(k[1])<=3)!=(b=='A'):continue
    o+='\n'+k+' · '+a+' · '+routes[a]['locator']+'\n\n    '+'\n    '.join(z[a][-1]['values'])+'\n'
 return o
def generate():
 return {'MATHEMATICAL_RESULTS.md':math(),'PV_TRACE.md':pv()}
if __name__=='__main__':
 for name,s in generate().items():
  if sys.argv[1:]==['--emit']:(base/name).write_text(s)
  else:need(len(sys.argv)==1 and (base/name).read_text()==s,'index '+name)

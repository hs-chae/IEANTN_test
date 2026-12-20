"""Offline single-file report from the two locked study layers."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from display import *
import ledger,interpret,half,robust,bridge_note,note
s=load(study/'summary.json')
z=load(study/'verdicts.json')
cost=load(study/'cost.json')
short={'earliest','positive','unit','half'}
def best(u):
 v=s[u][-1]['values']
 profiles={k:metrics({a:z[k][a]['rows'][3]for a in 'LRA'})for k in v}
 rows=[]
 for t,title in titles.items():
  row=[title]
  for a in arms:
   keys=[k for k,p in profiles.items()if k.split('-')[1]==a and p[t]!=None]
   if not keys:row+=['—','—'];continue
   top=(min if t in short else max)(profiles[k][t]for k in keys)
   win=[k for k in keys if profiles[k][t]==top]
   row+=[value(t,v[win[0]][t]),', '.join(ref(k)for k in win)if len(win)<6 else 'All six']
  rows.append(row)
 a=table(['Best supported','NL','From','Full','From'],rows)
 def links(ids):return ', '.join(ref(k)for k in ids)or '—'
 rows=[]
 for title,cols in [('LCM',list(titles)[:5]),('Ramanujan',list(titles)[5:9]),('Intervals',list(titles)[9:])]:
  ids=[k for k,p in profiles.items()if all(p[t]!=None for t in cols)]
  def dom(k,j):
   p,q=profiles[k],profiles[j]
   return all((p[t]<=q[t] if t in short else p[t]>=q[t])for t in cols)and any(p[t]!=q[t]for t in cols)
  rows.append([title,links([k for k in ids if not any(dom(j,k)for j in ids)]),links([k for k in profiles if k not in ids])])
 a+=more('Which complete submissions remain incomparable?',para('This additional comparison uses all five LCM, four Ramanujan or four interval coordinates together. A missing coordinate excludes that vector from this display only. The comparison uses independent guarantees, so it cannot certify a simultaneous gain and count. See the triple tables for simultaneous results.')+table(['Topic','Nondominated complete vectors','Incomplete vectors'],rows))
 return a
def audit_display():
 def n(u,t,v):
  return [sum(q[t]==v for k,q in s[u][-1]['values'].items() if k.split('-')[1]==a)for a in arms]
 for u,what,v,counts in [('W','slope400','14',[5,5]),('W','positive','x>alpha',[6,6]),('R','positive','x>alpha',[6,6]),('R','slope100','14',[6,6]),('W','half','z>=zeta',[4,3]),('R','half','z>=zeta',[5,5]),('U','earliest',173,[5,4]),('R','unit','x>=e*121885167413',[2,1]),('W','unit','x>=e*121885167413',[0,0])]:
  need(n(u,what,v)==counts,'narrative count')
 for name,x,y in [('generated',468910,468023),('compute',1198,1230),('academic',31,1),('gpu',48,54),('observed',780,1230),('wait300',15,15)]:
  need([a[-1] for a in cost['summary']['all'][name][:2]]==[x,y],name)
audit_display()
def intro():
 a=section('read','Findings · 18 matched pairs','No consistent advantage across the three problems')
 a+=para(r'<b>Full helped most visibly on unconditional analytic thresholds.</b> Its best proof gives Ramanujan positivity for every ~x~ with ~\log x\ge2101~, compared with ~3080~ for NL. For the half-count interval, the best log starts are ~2200~ and ~3140~ respectively. Full wins five of six paired comparisons on the latter.')
 a+=para(r'<b>NL produced stronger unconditional single-witness gains.</b> From ~10^{12}~ the best gain on the entire integer ray is approximately ~2363.226~ for NL and ~6~ for Full. NL wins all five pairs with two eligible values. In the sixth pair only Full supplied one. Multiplicity gives a different ranking.')
 a+=para(r'<b>The two conditional regimes often reached the same boundary.</b> All 24 researchers in W and R recovered the last real obstruction to positivity. Under RH all 12 also reached the sharp first correction ~14~ from log start ~100~. At the exact start for ~Y>1~, two RH researchers in NL and one in Full succeeded. The strongest interval error changes hands with the start.')
 a+=box('How to interpret a result','A scored statement passed written mathematical assessment under its listed inputs. Selected finite claims have independent computational checks. Neither arm completed an end-to-end Lean theorem or connected a source-first verified program to a new theorem. The sample cannot separate the effect of access from the instruction to exploit it.')
 a+=para('Start with '+link('#score','the six-pair tables')+' for typical outcomes, or '+link('#root','the strongest individual results')+' for mathematical details. The '+link('#ledger','researcher ledger')+' links the four checkpoints to the evidence. Expand tables with Enter and scroll wide formulas horizontally. The report works offline. External links point to reference material.')
 return a+'</section>'
def mathematics():
 a=section('root','04 · Standalone results','What is justified on the whole ray?')
 a+=para('These best values come from different researchers. Combining the entries of a column into one claim would overstate the result. The integral losses are defined in section 03. An inequality sign before a gain denotes an open limit.')
 for u in 'UWR':
  a+='<h3>'+names[u]+'</h3>'+best(u)
  if u=='U':
   a+=para('Nine of twelve submissions reached the first possible integer. Neither side supplied an eligible positive Ramanujan correction at the two fixed starts or a positive interval fraction at 100 or 400. Full’s unit-ray advantage consists of four earlier starts and two additional cases of coverage.')
  if u=='W':
   a+=para('Full wins four pairs on each fixed interval fraction, the same pairs three times. '+ref('W4-full-0')+' supplies the best three guarantees. Its correction at 100 is also strongest despite NL winning four pairs there. Five submissions in each arm reach 14 at 400. No one reaches the exact unit jump in this regime.')
  if u=='R':
   a+=para(ref('R3-full-0')+' combines signed zero contributions for the strongest bound at 100. '+ref('R3-NL-0')+r' gives the smaller loss at 400 and 4000. At 100 its proposed localization fails because the main term increases by about ~2.427\cdot10^{-12}~ over the next log unit, less than the comparison loss of ~1.728\cdot10^{-11}~. The uniform lower bound survives. A finite characterization of an optimum without completing the search receives no numerical credit.')
 a+=interpret.endpoints()+bridge_note.write(r,'U6-NL-0')
 a+='<h3>Multiplicity near the optimal gain</h3>'
 a+=para(ref('U6-NL-0')+r' and several others obtained the leading scale ~(3-2\sqrt2)\sqrt n/\log n~ and higher inverse-log terms without global zero assumptions. '+ref('R3-NL-0')+' goes further. For each prime power define')
 a+=eq(r'd(p^j)=n\log\left(1+\frac{p-1}{p(p^j-1)}\right)-\frac{\log p}{\log n},\qquad B=\sum_{p,j\ge1}\max(d(p^j),0)-\sum_{p^j\le n}d(p^j).')
 a+=para(r'The first sum ranges over primes and positive exponents. The difference between item totals for ~m~ and ~L_n~ exceeds ~n\log(\sigma(m)/\sigma(L_n))~ when ~m<L_n~. Allowing every profitable item gives an upper bound. The reverse construction raises exponents near the square root, deletes primes close to ~n~ and controls the final size with finer swaps. The submission places the maximum gain within ~O_\epsilon(n^{1/15+\epsilon})~ of ~B~ unconditionally and within ~O(\log n)~ under RH.')
 a+=para(r'Let ~R~ count the successful integers above strict gain ~B-E~. The submitted asymptotic is')
 a+=eq(r'\log R\sim\pi\sqrt{\frac{2nE}{3\log n}}\qquad(n^{2/15+\epsilon}\le E\le B).')
 a+=para(r'Here ~\pi~ is the circle constant. The unconditional extension uses '+link('https://arxiv.org/pdf/2405.20552v2','Guth and Maynard, Corollary 1.3 and §13.2')+r' for short intervals. RH extends the lower range to ~n^\epsilon~. Independently '+ref('W6-full-0')+r' obtains the same leading law unconditionally using deficit from the true maximum at least ~\sqrt n/(\log n)^J~ for each fixed ~J~. These are eventual estimates. They imply no particular entry of the finite table. Two other proposed upper bounds used divergent infinite products and were excluded.')
 a+=para('The largest RH-arm LCM gains at a million and a trillion come from '+ref('R1-NL-0')+' and '+ref('R1-full-0')+' respectively. Both LCM constructions use unconditional inputs. Assignment to an RH arm alone cannot identify a benefit of RH. The strongest evidence for the use of the hypothesis is in the short-interval error and explicit correction, where the proofs use square-root scale prime estimates.')
 a+='<h3>The last short-interval obstruction</h3>'+para(r'The symbol ~\zeta_0~ here denotes the positive crossing near 80.79 million. This is a prime-count discontinuity. Four NL and three Full submissions in W and five on each side in R reached it. The following example shows why an independent confirmation of a number need not rescue the originating proof.')
 a+=half.proof(r,'W1-full-0')
 return a+'</section>'
def sensitivity():
 a=section('literature','05 · Robustness','How much depends on the literature?')
 a+=para('U means free of a global zero hypothesis. It still relies on the stated mathematical literature, including cited finite computations. The main columns use the decisions made after challenging the applicability of those inputs. The resulting proofs are subject to those inputs. The experiment includes no blanket verification of all primary sources.')
 a+='<h3>Changing a zero-free input can reverse the comparison</h3>'
 a+=para('In '+link('https://arxiv.org/pdf/2603.21490v1#page=8','Bellotti, Trudgian and Yang, v1, Theorem 1 and Lemma 1 table, p. 8')+r', the asserted classical region for ~t\ge3~ is ~\sigma>1-1/(4.896\log t)~. The printed parameter ~A_0=1/4.8596~ exceeds the final ~0.204248\ldots~ that must beat it. The theorem’s reciprocal would fit. Readers also flagged the normalization of the test function in the closing argument. This leaves the proof in that edition unresolved here. It does not disprove the region.')
 a+=para('The alternative U table below records additional deductions from the challenge reports. B takes that preprint’s region as an input. S adds '+link('https://arxiv.org/pdf/2602.05614v1','Revers, Theorem 1.1(a)')+', M uses '+link('https://arxiv.org/pdf/2511.14736','the moment estimates, Lemma 6.7 and Corollary 6.8')+' and C denotes '+link('https://arxiv.org/pdf/2512.15709v1','Chirre and Helfgott, Corollary 1.3')+'. The abbreviations identify dependencies of these particular alternatives. An individual reference may occur in other primary proofs. The table is a sensitivity analysis, without a change to the locked scores.')
 rows=[]
 for k in sorted(s['U'][-1]['values']):
  x,y,c=load(study/'sensitivity.json')[z[k]['tag']]
  row=s['U'][-1]['values'][k]
  rows.append([ref(k),th(row['positive']),th(row['half']),c if x else 'Requires stronger strip',th(x if x=='x>alpha'else 't>='+x if x else ''),th('t>='+y if y else '')])
 a+=table(['Run','Main positive','Main half','Additional inputs','Alternative positive','Alternative half'],rows)
 a+=para('The most striking change is '+ref('U5-NL-0')+r'. Its alternative gives the exact open positive ray, ~Y>1~ from log start 791 and the half bound from 29.84. '+ref('U4-full-0')+' also reports 1743 and 1803 without S. These preprint dependencies differ from imposing RH. An additional global strip in U or a seven-eighths strip in W remains outside the comparison.')
 a+=more('Can a weaker region recover the positivity argument?',robust.proof(r,'U5-NL-0'))
 a+=para('For the RH table, '+link('https://arxiv.org/pdf/2312.05628v4','Lee and Nosal, v4, Theorem 1.2(3)')+r' is used for the refined large-argument estimate ~|\theta(x)-x|\le\sqrt x\,t(t-\log t)/(8\pi)~ at ~t\ge100~ in certain comparisons. Intermediate lemmas and small-height restrictions matter. The specialist and second reports retain the arguments and objections. The basic square-root bound below gives a separate comparison at the same three starts. Quoted finite theorems of Büthe and Axler remain external even where a different finite range was checked here.')
 a+=interpret.comparison()
 a+='<h3>Direct published estimates for the new interval question</h3>'
 a+=para('The coordinator applied the same two-endpoint argument to two literature bounds. These sufficient log starts are rounded upwards. The lower bounds for fixed starts are rounded down. They do not compete in the paired table.')
 d=load(study/'interval.json')
 def lower(k,t):
  if t not in d[k]['brackets']:return '—'
  return mathml('0.'+str(d[k]['brackets'][t][0]*10**26//d[k]['scale']).zfill(26))
 a+=table(['Input','Half start','100','400','4000'],[[title,mathml(d[k]['half'])]+[lower(k,t)for t in ['100','400','4000']]for k,title in [('U','FKS2, Cor. 22'),('R','Schoenfeld under RH')]])
 a+=more('Inspect the two theorems and the error calculation',note.benchmark(r))
 a+=para('For example, the basic unconditional argument gives a fraction above 0.99378199 from log start 4000. A successful result on that coordinate can still be weaker than this benchmark. The quoted comparison is a separate calculation. The report does not claim a literature record.')
 return a+'</section>'
def mechanisms():
 a=section('use','06 · Attribution after score lock','Which resources changed an argument?')
 a+=para('The mathematical '+link(repo+'/commit/'+(base/'control/rankcommit').read_text().strip(),'score lock')+' preceded inspection of research call histories for attribution. Evidence below combines observed file accesses, the submitted mathematics and its own account. A matching idea and an earlier read support a route of influence. They cannot show what the same researcher would have done without the file.')
 a+=para('All 18 Full researchers opened network files. Three scanned 35,449 names each. That breadth gives little evidence of understanding. Direct blueprint reads occurred in 14 of 18 NL and 9 of 18 Full runs, excluding local search results. The common prime-window table entered the main LCM constructions of four NL runs (U3, W1, W4, W6) and nine Full runs (U2, U3, U6, W2, W3, W4, R2, R4, R6). We counted a row or a bound used in a proof. W6 Full’s optional alternative is excluded.')
 a+=table(['Run and calls','Observed route','Mathematical consequence'],[
 [ref('W4-full-0')+' · 39, 43','MomentPNT primary map, MomentSourceInputs and KLN material, then the common moment paper',r'The proof turns density information into a weighted zero sum and passes through ~\psi~ and ~\theta~ to prime counts. The shifted factor ~0.000114t/(t-84)~ enters the tail. Best W interval losses and correction 12.65 at 100.'],
 [ref('W2-full-0')+' · 21–23, 38–42','LcmDev, CH2.v6 and DensitySolution','Two different constructions. The weak strip calls for a new bound on the tail. The resulting unit start 43 loses to 31.2 in its pair.'],
 [ref('W5-full-0')+' · 41, 43','QRHPropagation density replay and numeric definitions','The reciprocal-sum structure is portable. The original zero strip is stronger than W. The adapted bound produces an interval loss and the exact half start, also reached elsewhere.'],
 [ref('U4-full-0')+' · 14, 16','FKS2.v9, CH2.v10, Table4Evolution and WinnerBetaA','The conditional transfer is rejected. A taper and revised density argument overcome a faulty earlier diagonal estimate. The ordinary region with denominator 5.5666305 is sufficient for the leading U ray. The new proof cannot be attributed wholly to the library.'],
 [ref('R3-full-0')+' · 55, 57','RHPrimeCounting and RHOcticEvolution','Signed zero pairing reduces the loss at 100. Its NL partner’s independent argument is stronger at the two larger starts.'],
 [ref('R1-full-0')+' · 18, 19','Lcm.v2 and LcmDev','Integer padding supports a large deletion construction. The best RH-arm gain from a trillion is about 4031.96. Incomplete partial blocks elsewhere remain gaps.'],
 [ref('R4-full-0')+' · 40','PrimeWindows','A Mellin minorant follows inspection of the window material. A different proof in its NL pair gets an earlier half start.'],
 [ref('R5-NL-0')+' · 14, 71–72','Blueprint tertiary discussion, local Lean development','A prime-power price argument leads to a checked algebraic step. The researcher repaired a failed first compilation. The whole construction has a written proof.'],
 [ref('R6-NL-0')+' · 67–70','Mertens material and local arithmetic','The reciprocal computation has a checked remainder lemma. The accelerator implementation and downstream count were outside that lemma.']])
 a+=para('For the source trail, use '+code('study/trace.json.gz')+' with the call number and assignment. The file dictionary and indices record actual reads. Use '+code('Evidence.md')+' when present to compare explanations with the proof. The attempted searches, code and outputs serve different purposes. We found no controlled timing comparison that establishes an inherited program speedup as the cause of a stronger theorem.')
 a+='<h3>Execution failures were scientifically informative</h3>'
 a+=para(ref('U1-full-0')+' timed out on a kernel at call 39 after waiting for the accelerator. Cooperative work at 42 and 44 extended the computation. A middle range was still missing. '+ref('R6-full-0')+' had 461 bins requiring refinement. The later check resolved them. '+ref('W1-full-0')+' reproduced every margin on another device, yet the iterator flaw described above still limits what this submission proved.')
 a+=para('Two Lean files recompiled in the sealed tool view. '+code('higher_step')+' and '+code('remainder_bound')+' depend on '+code('propext')+', '+code('Classical.choice')+' and '+code('Quot.sound')+'. These results cover local mathematics. No new full theorem was proved in Lean. No researcher established correspondence of actual C, C++ or CUDA source with a formal execution model, proved program correctness and connected its output to the IEANTN consumer. Consequently the study gives no measured causal benefit of source-first PV. Conventional runs rely on code review, compiler, libraries, runtime, operating system, accelerator APIs and hardware.')
 return a+'</section>'
def checks():
 a=section('controls','07 · Design and checks','What the isolation and execution logs establish')
 a+=para('The '+link(repo+'/commit/'+pin,'preregistration')+' fixed six pairs per regime. The schedule used two waves of nine pairs and the order seed '+code('blueprint-offline-1-20261220')+'. All 36 ephemeral GPT-6.3 Astra sessions completed all four rounds, with no researcher restart, replacement or exclusion. The provider reported '+code(cfg['model'])+' with high reasoning and exposed no sampling seed or weights digest. Only model inference went through the host. There was no expert assistance or researcher delegation service.')
 a+=more('Read the two verbatim arm instructions',''.join('<h4>'+name+'</h4><p>'+esc((base/'design'/arm).read_text())+'</p>'for arm,name in [('NL','NL-Pushed'),('full','Full IEANTN-Pushed')])+para('The packet includes the shared problem in '+code('design/common.txt')+', the three assumption texts and every continuation in '+code('design/turns')+'. The controller receipts commit the assembled prompts.'))
 a+=para('Each session had a private work directory and temporary storage. Input trees were read-only. Separate Linux namespaces restricted mounts, network, processes and IPC. Tests used both CPU and accelerator launchers. Common PDFs, Python and Mathlib worked. Host files, parent paths, private caches, forbidden imports in NL, DNS, direct network requests and a known reachable host listener were tested. A control outside isolation reached the listener. The Full view exposed the actual additional files. The NL view denied them.')
 pre=load(base/'receipts/isolation_preflight.json')['checks'];adv=load(base/'receipts/adversarial.json')
 need(all(x is True for x in list(pre.values())+list(adv.values())),'failed control')
 a+=para(f'The evidence covers {len(pre)} preflight checks, {len(adv)} arm and device checks and two sacrificial model sessions. The input scan flagged the name IEANTN in the shared blueprint chapter and its index. Both occurrences were allowed public content. The release includes the original probes, exact scan predicates and results.')
 a+=para('The path audit reconciled 203,255 per-call file events across 35,564 distinct input names, with no reported event overflow. NL events on the assigned trees all pointed into the common materials. Local search results were matched to the frozen passages. The returned-text scan checked response hashes and searched for retrieval, credential and treatment markers. Five researcher returns were truncated by the tool. Ten calls were refused by quota. The reviewers had no network library mount and their own path monitoring was off. We checked their returned text separately.')
 a+=box('No observed in-experiment unauthorized access','This applies to the tested boundaries, observed researcher reads and returned outputs. File events show access, not comprehension. Pattern checks can miss indirect knowledge. Neither pretraining nor every possible channel is excluded. No pair met the disclosure exclusion rule.')
 a+='<h3>Matched allocations and actual use</h3>'
 a+=para('The shared local image included system Python 3.10, NumPy, SciPy, SymPy, GCC and G++ 11.4, NVCC, Lean 4.34.0-rc2 and Mathlib. Full had no extra executable tool service. The CPU budget allowed four logical processors, 48 GiB of address space per process and 300 seconds per command. The shared H100 allowed serialized 45-second calls, subject to at least 10 GiB free and load at most 95%. Requested disk and accelerator memory were 8 GiB and 1 GiB. These two requests were soft limits.')
 a+=para('Entries give the median and observed range. The last column takes the difference inside each pair before computing its distribution. Resource use and shell time include failed attempts.')
 a+=ledger.costtable(cost)
 a+=para('The arms generated 468,910 and 468,023 tokens in aggregate. Total input including cache was 86.28 and 93.56 million. NL and Full made 31 and one index requests respectively, in addition to directly reading local files. Fifteen 300-second command timeouts were recorded per arm. Of 48 NL and 54 Full GPU requests, 45 and 50 returned zero. Queuing, caching and context costs varied. The CPU and memory sampler observed only 780 of 1,198 NL commands and 1,230 of 1,230 Full commands. Short calls can escape sampling. These are lower-fidelity estimates, unsuitable for a claim of greater efficiency.')
 rows=[]
 for u in names:
  for arm in arms:
   def cell(f):
    v=f['rates'][arm]
    return ' · '.join(map(str,v+[sum(bool(x['half'])for k,x in f['values'].items()if k.split('-')[1]==arm)]))
   rows.append([u+' '+arm.replace('full','Full')]+[cell(f)for f in s[u]])
 a+=more('Coverage over time',para('Each cell gives the number out of six with an LCM ray, a positive Ramanujan ray, an effective positive lower bound, a unit ray and a half-count ray, in that order.')+table(['Arm','25%','50%','75%','100%'],rows))
 a+='<h3>What the reviews covered</h3>'
 a+=para('After each pair sealed its manuscripts, three fresh readers per researcher examined LCM, Ramanujan and intervals separately. After all submissions closed, 36 additional readers challenged the manuscripts with the first reports available. The reviewers are model-based. They may share mathematical blind spots. We masked paths and withheld use notes, though distinctive arguments can suggest an assignment. The coordinator reconciled conflicting readings. The original objections and reasons for changes are retained.')
 a+=para('There were 108 selected specialist reports and 36 challenges. The interval form rejected 21 symbolic entries. After three format failures in each of four cases the earliest complete symbolic report was kept for reconciliation. Seventeen unselected format attempts and one startup failure remain recorded. Two first rounds ran out of calls before saving a manuscript. Their sealed mathematical messages are in '+code('study/fallback.json')+'. No reviewer repair was added to an autonomous score.')
 a+=para('A supplementary sandbox run tried 562 distinct default Python, C and C++ entry points under a 95-second and 24 GiB limit. Of these, 434 exited normally, 65 returned 1, 49 timed out, and seven each returned 134 and 139. These include incomplete drafts and programs requiring arguments. We separately executed 103 compilation and checking steps in 20 targeted groups on alternate H100s with up to 180 seconds. All returned zero. Earlier shared-device attempts, including two timeouts, are retained separately. These additional resources were for validation only.')
 a+=para('The independent prime-window, small-divisor, endpoint, density and sieve computations have separate scripts. Successful compilation or matching output cannot validate an invalid argument. An unresolved dependence stays visible even if the numerical output looks right. The release omits private conversations, credentials, bulk journal PDFs and disposable binaries. Manuscripts, source objects, reviewer decisions, command receipts, output hashes and instructions for rebuilding the frozen inputs are in the evidence packet.')
 a+='<h3>Sampling uncertainty</h3>'
 tests=[(F(d['two_sided_sign_both']),u,t)for u in names for t,d in s[u][-1]['paired'].items()]
 a+=para('At most six pairs contribute to each comparison. Among the 39 final projections the smallest unadjusted two-sided sign probability on jointly supported, untied pairs is '+mathml(str(min(tests)[0]))+'. Missing results are evaluated separately. Repeated outcomes in the same manuscript and nested ranges are correlated. These descriptive contrasts support no general advantage across problems or causal interpretation of the difference between regimes.')
 a+=more('Two-sided sign calculations',table(['Regime','Coordinate','Both report','One-sided coverage'],[[u,titles[t],mathml(str(p)),mathml(s[u][-1]['paired'][t]['two_sided_sign_coverage'])]for p,u,t in sorted(tests)])+para('We double the smaller binomial tail and cap it at one. With no unequal observations the entry is one. These are reference calculations under exchangeable independent signs. We applied no multiplicity correction.'))
 return a+'</section>'
def conclusion():
 a=section('next','09 · Proposal only','What would distinguish access from encouragement?')
 a+=para('A future experiment could independently randomize availability of the extra library and the strength of the instruction to use available resources. Keep the common blueprint, corpus and tool budgets fixed. Balance the four combinations within new matched tasks. Use fresh sessions, block by hypothesis and hardware window, and repeat the same score lock before reading usage histories.')
 a+=para('Choose tasks with room for improvement, such as jointly maximizing the count and gain at fixed thresholds or reducing the conditional interval loss at several starts. Avoid relying on positivity alone where both arms already reach the exact endpoint. Predefine complete coverage, separately test gains among paired successes, and size the study for a specified effect with allowance for missing proofs. A later targeted comparison could vary access to an actual program and its verification proof while keeping its numerical theorem common.')
 a+=box('Phase 1 ends here','Only the two pushed conditions were run. The proposed controls have not been launched. Earlier experiments and the original locked scores remain unchanged.')
 a+=para('Start with the '+sf('README.md','reproduction guide')+' in the packet. Verify '+code('SHA256SUMS')+' before running the offline analysis. The complete results table and receipts are also readable without executing participant code.')
 return a+'</section>'
def main():
 nav=[('read','Findings'),('design','Design'),('scope','Questions'),('score','Pairs'),('root','Bests'),('literature','Sensitivity'),('use','Resource use'),('controls','Controls'),('ledger','36 records'),('next','Proposal')]
 print(header(nav)+intro()+design()+questions()+scoreboard(s)+mathematics()+sensitivity()+mechanisms()+checks()+ledger.ledger(s,z)+conclusion()+'</main></body></html>')
if __name__=='__main__':main()

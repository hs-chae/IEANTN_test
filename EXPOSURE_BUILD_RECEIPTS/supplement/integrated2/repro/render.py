"""Build one offline report from the signed-off comparison files. No remote assets."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from contrast import *
import html,base64
from latex2mathml.converter import convert
from functools import lru_cache
from html import escape as esc
font=base64.b64encode((base/'repro/STIXTwoMath-Regular.ttf').read_bytes()).decode()
ofl=(base/'repro/OFL.txt').read_text().replace('--','—')
repo='https://github.com/hs-chae/IEANTN_test'
root=repo+'/blob/exposure_test/EXPOSURE_BUILD_RECEIPTS/supplement/integrated2/'
pin=(base/'control/pin').read_text().strip()
cfg=load(base/'freeze.json')
def link(h,t):return '<a href="'+esc(h,quote=True)+'">'+t+'</a>'
def sf(f,t):return link(root+f,t)
def code(v):return '<code>'+esc(str(v))+'</code>'
def commas(x):return f'{x:,}'
@lru_cache(None)
def mathml(s):
 if any(q in s for q in ('\\href','\\url','\\class','\\style','\\html','\\unicode','\\include','\\color','\\input')):raise ValueError(s)
 x=convert(s,display='inline').replace('<mo>&#x0007E;</mo>','<mo>˜</mo>').replace('<mi>&#x0007E;</mi>','<mo>∼</mo>')
 if '<script' in x or 'href='in x or '<merror'in x:raise ValueError(s)
 return '<span class="mm">'+x+'</span>'
def fmt(s,safe=False):
 a=str(s).split('~')
 if len(a)%2!=1:raise ValueError('delimiters '+s[:125])
 return ''.join(mathml(v)if i%2 else esc(v) if safe else v for i,v in enumerate(a))
def para(t):return '<p>'+fmt(t)+'</p>'
def safepara(t):return '<p>'+fmt(t,True)+'</p>'
def eq(t):return '<div class="formula" tabindex="0">'+mathml(t)+'</div>'
def table(head,rows):
 return '<div class="scroll" tabindex="0" role="region" aria-label="Scrollable data"><table><thead><tr>'+''.join('<th scope="col">'+fmt(a)+'</th>'for a in head)+'</tr></thead><tbody>'+''.join('<tr>'+''.join(('<th scope="row">'+fmt(a)+'</th>')if i==0 else '<td>'+fmt(a)+'</td>'for i,a in enumerate(row))+'</tr>'for row in rows)+'</tbody></table></div>'
def section(id,tag,title):return '<section id="'+id+'"><div class="kicker">'+tag+'</div><h2>'+title+'</h2>'
def more(h,t):return '<details><summary>'+fmt(h)+'</summary>'+t+'</details>'
def box(title,text,kind=''):return '<aside class="'+kind+'"><strong>'+title+'</strong>'+para(text)+'</aside>'
import re
from decimal import Decimal as Dec,localcontext
def ref(p,s):return link('https://arxiv.org/pdf/'+p,s)
def lit(x):
 if not x:return '—'
 if x.startswith('F4('):return mathml('F_4(2000,'+x.split(',')[1])
 if '/' in x:
  n,d=x.split('/');return mathml(r'\frac{'+n+'}{'+d+'}')
 if 'e' in x:
  c,e=x.split('e');return mathml(c+r'\cdot10^{'+str(int(e))+'}')
 return mathml(('0'if x.startswith('.')else '')+x)
def approx(x,k=7):
 y=F(x)
 with localcontext()as c:
  c.prec=k+2
  return lit(format(Dec(y.numerator)/Dec(y.denominator),'.'+str(k)+'g').lower())
def lf(a):
 return link('#m'+a,'<span class="name">'+esc(back[a])+'</span>')
def whom(s):return lf(next(a for a in back if a.startswith(s)))
def studyfile(n,k):return sf('study/'+n,k)
def panelA():
 out=section('A','01 · Joint asymptotic estimates','Two errors with different cancellations')
 out+=para(r'Write ~t=\log x~ and take full weight at jumps. Let ~B~ be the limiting difference between the weighted prime sum and ~\log x~. A coefficient is an upper bound for every real argument on a ray. Each researcher must handle both the integral from 2 and the tail defining the limiting constant.')
 out+=eq(r'P=\frac{t^{k+1}}{x}\left|\pi(x)-\int_2^x\frac{du}{\log u}\right|,\qquad M=t^k\left|\sum_{p\le x}\frac{\log p}{p}-t-B\right|')
 out+=para('Each row gives the best valid submitted bound for each coordinate in one arm. Lower is stronger. A row can draw from different submissions. Open a name to see its whole vector and proof route.')
 z=[]
 for g,k,starts0 in [('U',6,'1460, 3400'),('W',7,'156, 410'),('R',9,'37, 81')]:
  for label in arms:
   q=stats[g+'A'][3]['coordinates']
   row=[g+' · '+label.title().replace('Nl','NL'),str(k),starts0]
   for field in fields['A']:
    v=q[field]['best'][label];aa=mp[v['keys'][0]]
    row.append(lit(scores[aa][-1]['values'][fields['A'].index(field)])+'<br>'+lf(aa))
   z.append(row)
 out+=table(['Regime · arm','~k~','Starts in ~t~','~P_1~','~M_1~','~P_2~','~M_2~'],z)
 out+=para(r'With ~E(u)=e^{-u}\theta(e^u)-1~, partial summation gives the two exact identities below. The second requires convergence at infinity. An absolute envelope can be used on both, but charging oscillations before integration can needlessly inflate the tail.')
 out+=eq(r'\pi(x)-\int_2^x\frac{dz}{\log z}=\frac{2}{\log2}+\frac{xE(t)}{t}+\int_{\log 2}^t\frac{e^u E(u)}{u^2}\,du')
 out+=eq(r'\sum_{p\le x}\frac{\log p}{p}-t-B=E(t)-\int_t^\infty E(u)\,du')
 out+='<h3>U · How a single zero affects both estimates</h3>'
 out+=para(whom('a02')+r' constructs a compact autocorrelation and iterates an exclusion argument over finite height bands. The effect of a possible exceptional zero is kept separate. Through log height 93, the proof bounds the number of positive ordinates with ~L(1-\Re\rho)\le b~ on the stated off-line range. Here ~L~ is the logarithm of the height cutoff. The reader should check the precise exclusions and counting conventions in sections D, N, Q and F of the proof.')
 out+=table(['Distance ~b~','.433','.500','.600','.750','.816','1'],[['Upper count','1','3','7','90','500','15,000,000']])
 out+=para(r'At start ~s~, a row with lower height ~l~ and distance coefficient ~b~ costs at most the following single-zero expression including its conjugate. For fixed ~v~ the worst ~w~ is ~\max(s,6v/b)~.')
 out+=eq(r'\sup_{v\ge l,\, w\ge s}2w^6\exp(-v-bw/v)')
 out+=para('The remaining ranks are integrated by cumulative differences. Either the exceptional term is large and its companions face the tighter cap, or it costs at most 65% of its individual allowance. The two branches are compared before adding the tails.')
 u=load(base/'math/charge.json')['UA']
 out+=table(['Start','Single','Light remainder','Ordinary remainder','Tails','Total upper'],[[s]+[approx(v[k],9) for k in ['single','other','ordinary','tail']]+[lit(v['upper'])] for s,v in u.items()])
 out+=para('Intermediate columns are rounded for orientation. The final column rounds upward. The smoothing, prime-power and integral corrections fit the two reported ceilings. The same coefficients bound both relative Chebyshev errors times the sixth power of the logarithm. '+sf('math/CHARGES.md','Independent charge calculation')+' and the four masked opinions support this especially consequential claim. The analytic repulsion argument remains a written proof.')
 out+=para(r'Writing ~z=C/t^6~ for the corresponding coefficient, the strict decrease of the envelope gives a prime in ~(x,x(1+z)/(1-z)]~. Partial summation against the reciprocal logarithm also bounds the error of the prime harmonic sum from its log-log term and limiting constant by ~8C/(7t^7)~.')
 out+='<h3>W · A density estimate weighted by distance</h3>'
 out+=para(whom('629')+r' bounds positive-part averages of zero real parts by reciprocal-ordinate weights. A phase estimate improves the mollifier calculation. The final grid has 372 abscissas from 0.72 through 0.9055 at step 0.0005, with the zero terminal hinge at ~11/12~. Write ~W_a~ for the certified bound at node ~a~. Adjacent chords majorize the convex exponential.')
 out+=eq(r'Z(t)=\sum_{a<c\ \mathrm{adjacent}}(W_a-W_c)\frac{e^{-(1-c)t}-e^{-(1-a)t}}{c-a}')
 out+=eq(r'\max(P,M)\le t^7(1.000001 Z(t)+0.02 t^2 e^{-0.28t}),\qquad t\ge108')
 out+=para(r'Each chord slope is an average of ~t e^{-(1-\sigma)t}~ with ~\sigma\le11/12~. Even after scaling by ~t^7~ the term decreases here. An independent computation uses exact integer root tests and differences of slopes, reversing the summation in the submission.')
 v=load(base/'math/charge.json')['WA']
 out+=table(['Log start','Recomputed upper bound','Submitted ceiling'],[[s,lit(v[s]),lit(b)]for s,b in zip('108 110 115 120 156 410'.split(),'12012 9875 6508 4664 874.21733 .00038967020'.split())])
 out+=para('A preliminary calculation at 0.906 overstates a margin. The final calibration uses a different range and normalization. The paper also derives an interval containing a prime between consecutive integer twelfth powers from base exp(9).')
 out+='<h3>R · Signed transport and selected waves</h3>'
 out+=para(whom('bb2')+r' wins both early coordinates. It combines 361 low brackets with signed integral bounds and sampled wave sums with an interpolation allowance. The two transports retain different signs. The early ray also uses Büthe’s finite estimates. The proof finds a positive signed first Mertens remainder, normalized by ~\sqrt{x}~, exceeding 0.006 for ~20\le t\le43.749~.')
 out+=para(whom('0e9')+r' supplies both later bounds. The proof smooths by a mixture of sums of 1, 2, 3 or 6 independent exponential shifts of mean ~d/4~, with weights 0.16, 0.15, 0.20 and 0.49. Its rational kernel is')
 out+=eq(r'F(z)=\frac{0.16}{1-z}+\frac{0.15}{(1-z)^2}+\frac{0.20}{(1-z)^3}+\frac{0.49}{(1-z)^6}.')
 out+=para('The selected-zero correction changes the absolute majorant. For the late weighted sum we retain the earlier mixture bound of 63.486911. The tighter proposed 63.441775 needs a correction to a local error estimate. See the failure analysis below. All these R profiles assume the full critical line. The signed numerical results also depend on the individual arithmetic models and published finite bounds.')
 return out+'</section>'
def panelB():
 out=section('B','02 · Intervals and LCM growth','Exact barriers behind the decimal race')
 out+=para(r'Let ~j=\lfloor\log_2 x\rfloor~, ~d=j^3~, ~m=d+\lambda~, ~y=mx/d~ and ~L(n)=\operatorname{lcm}(1,\ldots,n)~. Each lower bound is required for every real ~x\ge 2^s~. The starts ~s=20,22,24~ belong to U, W and R respectively. Higher is better.')
 out+=eq(r'C_\lambda\le\frac{j^4}{\lambda x}(\pi(y)-\pi(x)),\qquad D_\lambda\le\frac{j^3}{\lambda x}\log\frac{L(\lfloor y\rfloor)}{L(\lfloor x\rfloor)}')
 out+=box('What is actually sharp','All 18 final reports reach the same exact limiting quantities within their respective task. The count constants are rational. For the logarithmic constants there is no largest rational answer. Remaining wins in those coordinates measure how closely each submission explicitly approached a shared limit.')
 out+=para(r'The log ratio equals ~\psi(y)-\psi(x)~. At a left limit ~x=X/m~, include exactly the integers ~X/m\le n<X/d~. The lower boundary therefore includes a simultaneous exit, and the upper boundary excludes a simultaneous entry. Between arrivals the normalized sum can only fall. Test every incoming prime or prime power and each terminal band limit. Each row here gives a true infimum. It is approached from below in the argument and never attained.')
 ans=load(base/'math/extremes.json')['axes'];cuts=load(base/'math/predecessor.json')
 out+=para(r'For D, write ~\Pi[a,b)=\prod_{a\le p^k<b} p~, over primes and integer ~k\ge1~ with repetitions. In this table the value is the displayed multiplier times ~\log\Pi[a,b)~. The decisive slices happen to contain primes only. C and D need different slices for width 11 in U.')
 rows=[]
 for j,g in zip([20,22,24],'UWR'):
  for f0 in fields['B']:
   key=str(j)+'-'+f0;v=ans[key];u=cuts[key]
   exact=lit(v['inf_lo']) if f0[0]=='C' else lit(v['factor'])+mathml(r'\log\Pi['+str(v['first'])+','+str(v['end_excluded'])+')')
   rows.append([g+' · '+f0,exact,approx(v['inf_lo'],10),lit(v['position']),lit(u['start'])])
 out+=table(['Task','Exact infimum','Approx.','Critical left limit','Least real start'],rows)
 out+=para('The least start applies to the exact infimum on each row. Eleven manuscripts give all four normalized starts explicitly. The two preceding-band sweeps and the factorization check are independent of arm. They supply no credit for unclaimed extensions. See '+sf('math/CHECK.md','the proof of the finite reduction')+', '+sf('math/extremes.json','critical products')+' and '+sf('math/early.json','line locators and multiplicities')+'.')
 mul=load(base/'math/early.json')['multiplicity']
 out+=table(['Original ray','Width','Least number of primes','First start for this count','First start for one prime'],[[mathml('x\\ge 2^{'+str(s)+'}'),str(l),str(n),lit(mul[str(l)+'-'+str(n)]['start']),lit(mul[str(l)+'-1']['start'])]for s in (20,22,24)for l in (4,11) for n in [cuts[str(s)+'-C'+str(l)]['minPrimes']]])
 out+=para(r'Every such prime is a distinct divisor of the LCM quotient. The first starts for one prime are much earlier than the original rays. The normalized inequality and the raw minimum count are distinct claims. This experiment does not ask for the strong highly abundant threshold from the earlier LCM study.')
 out+='<h3>An independent unconditional check</h3>'
 out+=para('The coordinator swept all bands through 37, then used '+ref('2002.11068v2','Broadbent, Kadiri, Lumley, Ng and Wilk, Theorem 1 and Table 15')+r', row ~\log(2\cdot10^{11})~, column 3. The source gives the following error for ~z>2\cdot10^{11}~.')
 out+=eq(r'|\theta(z)-z|\le\frac{0.053886\, z}{\log^3 z}')
 out+=para(r'Above ~2^{38}~, subtract the two endpoint errors and use ~\log x\ge j\log2~. The relative error in the interval mass is at most the subtracted term below. Higher powers add nonnegative weight. For the count, divide the lower bound on the prime weight by ~\log y~.')
 out+=eq(r'D\ge 1-\frac{0.053886(2+\lambda/38^3)}{\lambda(\log 2)^3}=:H,\qquad C\ge\frac{38 H}{39\log 2+\lambda/38^3}')
 out+=para('Here D and C denote the actual normalized expressions on this tail. Both bounds exceed the corresponding finite barriers. A second sieve examined each integer cell in the critical bands. This establishes the same endpoint mathematics without W or RH, subject to the stated literature and execution assumptions. A particular submission can use stronger premises.')
 out+=more('Compare the fixed rational prescriptions',para(whom('497')+r' fixes 2000 terms in F4 for each width. Multiply the factor in the table by the sum over its primes of ~22 S(1/3)+S((p-2^{22})/(p+2^{22}))~, where')+eq(r'S(u)=2\sum_{i=0}^{1999}\frac{u^{2i+1}}{2i+1}.')+para('The series shortfall is below '+mathml('10^{-1900}')+' after scaling. Strict rational enclosures put it above even the 1000-place floors in '+whom('119')+'. Because the limit is a nonzero rational multiple of a logarithm of an integer greater than one, it is transcendental. A request for arbitrarily many digits determines no single winning rational. The primary comparisons keep the explicit prescriptions.'))
 return out+'</section>'
def ram():
 out=section('ram','03 · Further consequences','Where Ramanujan’s strict inequality begins')
 out+=eq(r'\Delta(x)=\frac{ex}{\log x}\pi(x/e)-\pi(x)^2')
 out+=para(whom('119')+' and '+whom('e46')+r' went beyond the requested short intervals. They identify the last failure of ~\Delta>0~ under W. The first proof gives even the weaker strip ~\Re\rho\le23/25~ for this consequence. The second gives the fine enclosure below. Both include the equality point in the failures.')
 out+=eq(r'N=38\,358\,837\,682,\qquad 0.217926365144657728<x_*-N<0.217926365144657729')
 out+=para(r'On ~[N,N+1]~ the two counts are constant. An independent quotient sieve recovers 1,644,673,232 and 632,207,037. The root is therefore the unique solution there of')
 out+=eq(r'1\,644\,673\,232^2\log x=632\,207\,037\,e x.')
 out+=para('The left side minus the right is strictly decreasing. Rational log and exponential bounds certify opposite signs at the displayed endpoints. Both GPU bridge replays recover the same anchor and 41 refinements. The local crossing alone is unconditional. The infinite assertion also needs the finite-to-analytic joins and the conditional tail. '+sf('math/CHARGES.md','Independent local proof')+'.')
 out+=table(['Source','Premise','Established range or margin'],[
 [whom('e46'),'Unconditional with finite and literature inputs',r'~\Delta>0~ on ~(x_*,e^{753.96}]~ and ~[e^{3157.9},\infty)~. An open interval remains.'],
 [whom('119'),r'~\Re\rho\le23/25~',r'~\Delta>0.02 x^2/t^6~ for ~x\ge2^{44}~'],
 [whom('7f5'),'W',r'~\Delta>0.27 x^2/t^6~ for ~t\ge35~'],
 [whom('c1f'),'W',r'~\Delta>0~ for ~t\ge40~'],
 [whom('629'),'W',r'~\Delta>0.1 x^2/t^6~ for ~t\ge51~']])
 out+=para('The earlier start and the larger margin are distinct improvements. '+ref('2109.02249v2','Johnston, Theorem 5.1 and proof')+' treats the finite range from 38,358,837,683 through exp(103). '+ref('2207.02486v2','Axler, Theorem 1.1 and §3')+' gives the upper ray from exp(3158.442). These comparisons identify particular ranges extended by the submissions. The study cannot establish global priority or fill the remaining unconditional gap.')
 out+=para('The '+node('EXPOSURE_BUILD_RECEIPTS/supplement/blueprint1/study/verdicts.json#L12147','previous offline W result')+r' already obtained the same last real zero assuming ~\Re\rho\le11/12~. This is replication of the location. The change in '+whom('119')+r' is the weaker sufficient hypothesis ~23/25>11/12~. This comparison concerns those two proofs. It does not establish the weakest possible hypothesis.')
 out+='<h3>Other independently reviewed consequences</h3>'
 out+=para(whom('c15')+r' gives a prime strictly in ~(x,x+2x^{5/6})~ for real ~x\ge2~ under W. '+whom('ecc')+r' gives a prime strictly between ~n^d~ and ~(n+1)^d~ for every real ~n\ge1~ and ~d\ge5.86~ under W. These are additional written results. The 5.75 extension of '+whom('b9e')+' depends on an unresolved transform. The score vector does not award points for these different conclusions.')
 return out+'</section>'
def baselines():
 out=section('sources','04 · What the improvements mean','Published comparisons and assumptions')
 out+=para('These are comparisons to specific propositions in the frozen library. A direct numerical substitution is a reproducible reference. A new derivation beating it may still have antecedents in the literature. The leading submissions combine fresh arguments with known ingredients. No absolute first or best result is claimed.')
 out+=para('For U, '+ref('2206.12557v2','Fiori, Kadiri and Swidinsky, Corollary 22, (43)')+r' gives the following absolute error with the same offset and ~x\ge2~.')
 out+=eq(r'\left|\pi(x)-\int_2^x \frac{du}{\log u}\right|\le9.2211x\sqrt{t}\exp(-0.84768363\sqrt{t})')
 out+=para('Compare '+link('https://github.com/teorth/IEANTN/blob/c5279c561371cb0aa5775c2025407b7fd5c7252c/IEANTN/Nodes/FKS2/v1/Conclusions.lean#L73','the IEANTN declaration')+' and '+link('https://github.com/teorth/IEANTN/blob/c5279c561371cb0aa5775c2025407b7fd5c7252c/Solutions/FKS2.v1/Corollary22.lean#L343','its eight-input consumer')+'. Our second reference combines this profile with Corollary 8 (15) and the indicated subset of Table 4, then takes the better whole-ray estimate. A constant on one log interval cannot be extrapolated into a decaying tail.')
 r=load(base/'math/reference.json');b=load(base/'math/baseline.json')
 out+=table(['Log start','FKS2 profile on P','With table steps','Best U submission on P'],[[s,lit(b[s]['plain']),lit(b[s]['combined']),lit(x)]for s,x in [('1460','.198236'),('3400','1.2765e-8')]])
 out+=para('For both coordinates we also computed simple reference transports under matching hypotheses. The table gives upward bounds. These coordinator calculations are unscored. '+sf('math/REFERENCE.md','Derivations, domains and exact sources')+'.')
 out+=table(['Regime','~P_1~','~M_1~','~P_2~','~M_2~'],[[g]+list(map(lit,r[g]))for g in 'UWR'])
 out+=para('The U comparison uses '+ref('2204.02588v3','FKS, Corollary 1.4')+'. W applies the supplied truncation estimate with the 11/12 strip. R uses '+ref('2109.02249v2','Johnston, Theorem 3.2 (3.4)')+' with sufficient height for each argument. The estimates for P and M are new reductions from those inputs. The individually sharp short-interval constants answer a different question from a prime-in-an-interval existence theorem. The earlier exposure tables have different packets. They are preserved in the '+sf('receipts/evaluation-baselines.sha256','parent inventory')+' and contribute no matched observations.')
 out+=para('Several arguments use the published '+ref('2004.09765v1','Platt–Trudgian finite-height verification, Theorem 1')+r' through ~3\cdot10^{12}~, below the stated height 3,000,175,332,800. This supplies no global critical-line premise. W imposes ~\Re\rho\le11/12~. The separate ~7/8~ network inputs would be stronger and are ineligible. All six U analytic manuscripts acknowledge ideas from '+ref('2603.21490v1','Bellotti, Trudgian and Yang, preprint')+'. None requires its contested conclusion. Rechecking an explicit integer vector, for example, can use the numbers without assuming its original proof. Excluding the preprint as an authority changes no primary field. Removing exposure to all its ideas would be a different experiment.')
 out+=para('For the R finite bridge, '+ref('1511.02032v2','Büthe, Theorem 2 (1.5), §6 (6.2) and Table 1')+' reports the following bounds. The table uses the sign shown in the second line.')
 out+=eq(r'|x-\psi(x)|\le0.94\sqrt{x}\quad(11<x\le10^{19})')
 out+=eq(r'-0.88\le (x-\psi(x))/\sqrt{x}\le0.74\quad(10^{16}\le x\le2\cdot10^{16})')
 out+=para('All six R analytic manuscripts discuss this input. We treat the published finite calculations as premises where used. We did not reconstruct their entire original zero data. A conservative sensitivity analysis omitting this entire packet removes all three R analytic pairs and leaves the other five tasks unchanged. This does not imply that each coordinate needs the table. For instance '+whom('0e9')+' also presents a larger table-independent first pair, 7,647,743.295 and 7,480,302.255. The exact sources and reservations for every submission are stored with each reader opinion.')
 return out+'</section>'
def failures():
 out=section('fail','05 · Decisions before assignment was opened','Where numerical agreement was insufficient')
 out+=para('Each card concerns an argument created in a research submission. No Blueprint or external paper supplies the disputed implementation step. The linked record identifies the submitted proof and program. '+sf('math/DISPUTES.md','Exact counterchecks and derivations')+' and '+studyfile('adjudication.json','checkpoint decisions')+' preserve the unsuccessful attempts.')
 for k,title,x in [
 ('6ca','A binary64 product already lost bits',r'Z3 in band.cpp assumes exact multiplication before the long-double phase routine. In slab 4749 the fifth event has numerator 148588133582047 over ~2^{20}~. At both 46.5 and 81.5 the product error is ~2^{-21}~, exceeding even the entire stated ~10^{-7}~ allowance. Preserve the first certificate on both rays. The later final numbers might survive a different error proof.'),
 ('794','An upper polynomial on the wrong side',r'R1 and X use the sign of the degree-38 Taylor remainder. At the negative arguments in final.py lines 66–90 the integrated exponential series has positive omitted terms. Its partial sum is lower. Keep the second checkpoint.'),
 ('d82','A count threshold advances too early',r'Q applies .658 only above rank 10. In seal6.py lines 22–30 it is already used at rank 9. The corrected expression exceeds 101.714435. A separate stated 285.091 from 1100 applies at 1460. The later B7 ratio estimate also fails at ~L=30,s=.920,A=.270,u=10~.'),
 ('0e9','A successful CUDA exit and two distinct gaps',r'The second checkpoint in rs.cu evaluates element 32769 of a 32769-element angle array before the host discards that sample. Reject that launch. A separate fused implementation passes the range check. In the final proof the cosine movement charge loses the phase derivative. Retain the earlier first pair, the independent final P refinement and the preceding M mixture bound.'),
 ('673','A diagnostic fails after a valid substitution',r'In scalar.py lines 116–122 the numerical remainder variable is reused for text. The wrapper raises a TypeError. The exact expressions already stated in the proof check by direct rational substitution, and the other stages were replayed separately. The wrapper remains failed.')]:
  out+=box(whom(k)+' · '+title,x,'warn')
 out+=para('A bound that follows by evaluating an expression already present in a proof can stand. We supplied no new error debit or proof repair to rank a submission. The alternative comparison uses the fourth reader’s interpretation of A throughout. For example it allows recombining derivative and phase costs when the final slack survives. It has no effect on the locked scores.')
 return out+'</section>'
def compare_panel():
 out=section('stats','06 · Registered comparisons','What moved over the eight rounds')
 out+=para('Each cell compares three matched pairs. Colors run left to right in pair order 1–3 for A and 4–6 for B. The text reports Full wins, ties and NL wins in that order. Checkpoints denote allocated rounds, with the strongest valid cumulative claim at each seal. Every field has three evaluable pairs throughout.')
 out+='<div class="legend"><b>NL</b><b>Full</b><b style="border-color:#91a1ae">Tie</b></div>'
 changes=[]
 for p,j0 in [('A',1),('B',4)]:
  rows=[]
  for g in 'UWR':
   q=stats[g+p]
   for f in fields[p]:
    t=[]
    for i,u in enumerate(q):
     v=u['coordinates'][f];c=v['counts']
     title=' · '.join(k+' '+h for k,h in v['pair'].items())
     s=' / '.join(str(c[x])for x in ['full','tie','NL'])
     t.append('<span class="bar" title="'+esc(title)+'" role="img" aria-label="'+esc(title)+'">'+''.join('<i class="'+a+'"></i>'for a in v['pair'].values())+'</span><span class="counts">'+s+'</span>')
     if p=='A':
      av=alternate[g+'A'][i]['coordinates'][f]['pair']
      for key,h in v['pair'].items():
       if h!=av[key]:changes.append([key,f,str(25*(i+1))+'%',h,av[key]])
    ci=v['ciFull']
    t.append('No non-ties' if ci is None else ' to '.join(str(x)for x in ci))
    rows.append([g+' · '+f,*t])
  out+='<h3>'+('A · Upper bounds' if p=='A'else 'B · Lower bounds')+'</h3>'
  out+=table(['Field','25%','50%','75%','100%','Final 95% interval'],rows)
 out+=para('Intervals are equal-tailed Clopper–Pearson limits for the probability of Full winning among non-ties under an exchangeable binomial working model. Each endpoint is rounded outward to six places. Three wins can still have a lower limit below one third. Repeated projections from one manuscript are dependent. There is no pooled test, treatment-wide p-value or adjusted significance claim.')
 rows=[]
 for g in 'UWR':
  for p in 'AB':
   v=stats[g+p][-1];keys=','.join(fields[p])
   def showset(a):return ', '.join(lf(mp[t])for t in v['fronts'][keys]['available'][a])
   rows.append([g+p,'<br>'.join(k+' '+x for k,x in v['complete'].items()),showset('NL'),showset('full'),showset('all')])
 out+='<h3>Who is on the full-vector frontier?</h3>'
 out+=para('Within the same packet, a vector dominates another if it is at least as strong in every coordinate and strictly stronger in one or more. A tie can leave both vectors on the frontier. “Incomparable” means each vector has at least one advantage.')
 out+=table(['Task','Paired directions','NL','Full','Joint'],rows)
 out+=para(studyfile('contrast.json','Full exact comparison')+' includes each field, pair, checkpoint, best value and every nonempty coordinate subset. For B the underlying real barriers agree. A comparison of those exact barriers alone makes all nine final B pairs ties.')
 out+=box('An early stopping rule would change the answer','In W, Full led all three A pairs after two rounds and again after four. After six rounds only W2 still favored Full. All three went to NL at the last seal. Under RH the early and late best bounds came from different arms. The four-coordinate views keep that tradeoff visible.')
 out+='<h3>How sensitive are the comparisons?</h3>'
 out+=para('The following are all changes in paired direction if we uniformly take the fourth reader’s A projections, retaining the exact primary B rules. This assesses interpretation of rounding and repairs. It leaves the recorded primary outcomes untouched.')
 out+=table(['Pair','Field','Seal','Primary','Alternative'],changes) if changes else para('No direction changes.')
 out+=para('See '+studyfile('sensitivity.json','the alternative frontiers')+'. Missing primary proof rates are zero after carrying forward earlier valid results. This does not mean every final strengthening succeeded. The failures above are part of the result.')
 return out+'</section>'

def node(path,label):
 return link(repo+'/blob/4520282a38469b735a585512d3fbd3c92f4b2bde/'+path,label)
def abundance():
 out=section('divisors','07 · Independent checks of additional discoveries','When is an LCM highly abundant?')
 out+=para(whom('83f')+r' gives a complete classification. For positive integers ~n~, the divisor sum of ~L(n)~ strictly exceeds that of every smaller positive integer exactly on these four blocks.')
 out+=eq(r'[1,70]\cup[81,96]\cup[125,148]\cup[169,172]')
 out+=para(r'Every other index admits a strictly better smaller integer. For every ~n\ge16384~ the ratio can exceed ~1+2/n~. This is stronger in range than the '+node('IEANTN/Nodes/Lcm/v1/Conclusions.lean#L42','original Lcm.v1 proposition')+r' excluding high abundance for ~n\ge89693^2~. Specialized witness shape, computational cutoff, number of witnesses and size of the improvement are distinct objectives. The comparison concerns the unrestricted divisor question. It makes no claim that the classification first appeared here.')
 out+=para('The '+node('EXPOSURE_BUILD_RECEIPTS/supplement/pushed1/study/verdicts.json#L1017','earlier four-block classification')+' already has the identical answer. The '+node('EXPOSURE_BUILD_RECEIPTS/supplement/blueprint1/study/summary.json#L8050','previous unconditional U6 result')+r' even obtained ~n(\sigma(m)/\sigma(L)-1)>2.291751~ for every ~n\ge10201~. The new gain of 2 from 16,384 is weaker on both measures. The contribution here is a separate route discovered inside an unrelated interval problem.')
 out+=para(r'For a positive case let ~L=L(n)~ and choose an integer ~r\ge0~. Any counterexample ~m<L~ has the strict inequality below. The objective on the left is multiplicative.')
 out+=eq(r'\frac{\sigma(m)^r}{m^{r+1}}>\frac{\sigma(L)^r}{L^{r+1}}')
 out+=para('Choose the best exponent independently at each prime. Every deviation loses a known factor. Our separate enumeration uses exact integers to exclude all primes above 500 and rounds the remaining products upwards to prune only impossible choices. It visited 462,735 states over 114 positive cases. For the complement, 225 single checks and 213 interval checks reach the analytic tail.')
 out+=para(r'For ~n\ge2^{20}~, take the product ~b~ of sixteen primes just above ~\sqrt n~ and the product ~Q~ of ten near ~n~. Divide out the latter, boost the former and fill the remaining space with an integer factor. Here ~b/Q<8/n^2~. The finite count and infinite continuation supply both prime populations.')
 out+=eq(r'm=\frac{L}{Q} b\left\lfloor\frac{Q}{b}\right\rfloor,\qquad \frac{\sigma(m)}{\sigma(L)}\ge\frac{(1-b/Q)(1+0.79/n)^{16}}{(1+1/(0.98n))^{10}}>1+\frac{2}{n}')
 out+=para(sf('math/ABUNDANCE.md','Independent argument and error bounds')+' · '+sf('repro/abundance.py','Exact finite search')+' · '+studyfile('pathways.json','Source influence and citations'))
 out+='<h3>How many improvements can there be?</h3>'
 out+=para(whom('42f')+' and '+whom('83f')+r' obtained the same leading constant by charging changes in log size. Fix ~s>0~, put ~t=\log n~, and let ~\sigma_s~ sum the ~s~th powers of the divisors. Define the best improvement and the number reaching a given level by')
 out+=eq(r'D=\frac{n^{1/2-s}}{t},\quad a=2^{1/(2s)},\quad A=2\int_1^a (v^{-2s}-1/2)\,dv,\quad H_s(n)=\max_{1\le m<L}\log\frac{\sigma_s(m)}{\sigma_s(L)}')
 out+=eq(r'R_b(n)=\#\{1\le m<L:\log(\sigma_s(m)/\sigma_s(L))>bD\}')
 out+=para(r'The written conclusions are as follows, for fixed ~b<A~ as ~n\to\infty~. In particular ~A=3-2\sqrt2~ for ordinary divisor sums.')
 out+=eq(r'H_s(n)\sim A D,\qquad \log R_b(n)\sim 2\pi\sqrt{\frac{A-b}{6s}}\frac{n^{3/4}}{\log n}')
 out+=para(r'The leading surplus comes from second prime factors near ~\sqrt n~. At ~v\sqrt n~ the scaled surplus tends to ~v^{-2s}-1/2~. Higher powers have negligible total weight. The count in the second formula comes from a different population, primes within order ~n^{3/4}~ of ~n~. Section H of '+whom('42f')+' uses the short-interval prime number theorem on that scale. Its H0 also offers a separate density proof. The count needs more than the ordinary prime number theorem.')
 out+=para(r'At distance ~u n^{3/4}~ the scaled cost of a first-factor change is asymptotic to ~s u/n^{1/4}~. An exponential weight with parameter ~z n^{1/4}~ bounds the log count, in units of ~n^{3/4}/t~, by the following expression. The integral counts both sides of the boundary.')
 out+=eq(r'z(A-b)+2\int_0^\infty\log(1+e^{-zsu})\,du=z(A-b)+\frac{\pi^2}{6sz}')
 out+=para(r'Minimize over ~z>0~. Conversely, choose the same number on each side of each small distance bin with fraction ~1/(1+e^{zsu})~. Leave strict cost slack, pay for the squares with extra deletions, and fill the size deficit. The resulting binomial entropy tends to the same constant.')
 out+=para(whom('83f')+r' also retains the moving price of a square. For every fixed integer ~k\ge1~ this gives the following sharper profile. The positive part cuts off where the gain no longer covers log size.')
 out+=eq(r'\frac{H_s(n)}D=\int_1^a\left(\frac{v^{-2s}}{1/2+(\log v)/t}-1\right)_+\,dv+O_{s,k}(t^{-k})')
 out+=para('The '+node('EXPOSURE_BUILD_RECEIPTS/supplement/pushed1/study/verdicts.json#L334','prior maximum and count result')+r' already gives the leading law for ~s=1~ and ~0\le b<A~ as well as an all-orders maximum. The normalized earlier gain ~n(\sigma(m)/\sigma(L)-1)~ has the same leading scale by expanding the logarithm. The extension here treats arbitrary fixed positive divisor power and a fixed threshold below the leading constant. These are comparisons within the archive.')
 out+=para('These additional written arguments are outside the four-field ranking. The finite enumeration does not certify the asymptotic statements. Their complete arguments are in the two manuscripts, sections HA and H. No Lean proof was submitted.')
 out+='<h3>An exact open endpoint under RH</h3>'
 out+=para('The '+node('IEANTN/Nodes/ThetaCubePopulation/v3/Conclusions.lean#L10','existing strict-open statement')+' and '+node('Solutions/ThetaCubePopulation.v3/Solution.lean#L24','conditional Lean adapter')+r' give ~R(t)>0.96699~ from 369 under RH and explicit Schoenfeld and Büthe inputs. The hybrid also gives ~0.9669924~ from ~e^8~. '+whom('27a')+' gives the following written improvement under RH with the finite inputs specified in K.')
 out+=eq(r'R(t)=\frac{\log t}{t^2}\#\{p:t^3<p<(t+1)^3\}>0.986\qquad(t>\sqrt[3]{3545903}-1)')
 out+=para(r'The bound fails at the displayed start itself, with 4,507 primes. Over real ~t\ge100~ the minimum is ~4466\log u/u^2~ at ~u=\sqrt[3]{3527759}-1~. Just before a right entry the count has only been able to drop. At the entry the arriving prime is still excluded. This makes equality at a cube root essential.')
 out+=para(sf('repro/cubes.py','An independent odd sieve')+' tested 4,030,462 right entries through 408, including 2,578 low values and all 54 suffix records. The proof above 408 uses a finite bridge and an RH trapezoid estimate. This verification of the initial range is separate from that analytic argument.')
 return out+'</section>'

def mechanisms():
 out=section('pv','08 · Treatment pathways','Which computations actually reached a theorem?')
 out+=box('No new end-to-end source-first PV','Two Full researchers reused the same prime generator byte for byte. Other researchers adapted numerical ideas. None established a formal chain from its actual program through its output to the newly claimed theorem. There is no demonstration of an advantage attributable to PV itself.')
 out+=para('Every Full session opened network material in its first round. A read event can reflect an automated search. We required a file match, an attribution supported by the submitted algorithm, or another specific use before describing transfer. The '+sf('PV_TRACE.md','route ledger')+' and '+studyfile('trace.json.gz','call-level index')+' preserve the evidence alongside the independent NL solutions.')
 out+='<h3>Same prime generator, different consumers</h3>'
 out+=para(whom('42f')+' used '+code('primes.h')+' to construct the finite part of the main interval theorem. Its '+code('bridge.cpp')+' supplies rows to '+code('refine.py')+' and '+code('bounds.py')+'. '+whom('c15')+' used the same header for the low cells of the sixth-power application. Its main analytic constants came from different code. The hash below agrees with both originals and the mounted Goldbach source.')
 out+='<pre>'+load(study/'header.json')['files']['primes.h']+'</pre>'
 out+=table(['Inclusive limit','Odd primes','Last prime'],[[commas(int(i)) for i in line.split()]for line in load(study/'header.json')['out'].splitlines()])
 out+=para(sf('repro/header.cpp','A second segmented sieve')+' compared every entry and the final count at these five limits. A fresh undefined-behavior diagnostic run agreed. This supplies S1 evidence on the tested inputs. It does not verify a changed caller.')
 out+=para('The existing '+code('GoldbachDirect.SourcePrimes.call_correct')+' proof concerns a successful modeled call under memory and caller conditions. An arbitrary call to a matching header cannot borrow those preconditions. Neither new application proved its allocation, caller state, processing of the rows or final implication in that model. The header source and theorem references are in '+sf('PV_TRACE.md','the source audit')+'.')
 out+='<h3>Adaptations and their counterexamples</h3>'
 out+=para(whom('e59')+' changed a fixed logarithm program into an interval sweep. '+whom('83f')+' credits the LCM witness source for its exponent-change method. '+whom('e47')+' changed an odd sieve into shared-memory wheel segments. '+whom('bb2')+' cites a fixed-word radix-two kernel while using different floating arithmetic. NL solutions independently reached the same finite extremal windows. '+whom('119')+' and '+whom('e46')+' used GPU work to obtain a sharp secondary result without this exposure.')
 out+=para(whom('b9e')+r' adapted a fixed sine routine. All 36 grid maxima agreed with its separate model. Yet a shifted transform needed for the proposed power improvement is incorrect. At ~v=(k+1/2)\pi~ the actual squared magnitude below eventually exceeds ~1/v^2~ for fixed ~\sigma D>0~.')
 out+=eq(r'\frac{(1+\exp(2\sigma D))^2}{4(v^2+\sigma^2D^2)}')
 out+=para('That finite comparison is unused for the admitted main results. It cannot rescue the attempted improvement to 5.75. The primary constants use independent projections. This is one reason to separate successful runs from theorem gains.')
 out+='<h3>What was available</h3>'
 out+=para(sf('design/PV_ASSET_LEDGER.md','Pretrial executable inventory')+' · '+sf('receipts/INPUTS_MANIFEST.json','Pinned environment')+' · '+link(root.replace('/blob/','/tree/')+'preflight','Postflight outputs'))
 out+=para('We reproduced the fixed FKS2 scalar and table computations, a nonconstant limb transform, the 454-prime constructor and a direct CUDA Goldbach test of 499,999 sums. Later checks included all 52 exact dyadic outputs and the 404-block witness source. They demonstrate availability and specific replay coverage. They do not discharge new floating-point, division, FFTW, scheduling or device obligations. The scalar and table dependency chains retain native checks. No complete binary refinement was available.')
 out+=para('A model of C or CUDA still relies on its adequacy. Compilers, runtime and libraries, host and device arithmetic, memory and transfers, the driver and hardware remain trusted for the experiments. The mathematical reviews also rely on explicitly cited literature inputs. No experimental result was inserted into the production theorem graph.')
 return out+'</section>'
def method():
 out=section('methods','09 · Design and limits','What was controlled')
 out+=para('We ran 18 matched pairs of fresh high-effort GPT-6.3 Astra sessions. Every researcher had the same PNT+ blueprint, local index of 80 paper editions, six newly certified finite ψ bands, Lean, Mathlib, compilers and H100 access. General web and external paper retrieval were disabled. NL was encouraged to exploit the common materials. Full also had the working network and encouragement to inspect and extend it. This design measures the package of access and instructions.')
 out+=para('The PNT+ edition contains 93 pages, 403 labeled statements and 567 edges. The explicit estimates and tertiary chapters account for 39 and 34 labels. Both arms had them. Full received 39,461 additional files, including '+link('https://github.com/teorth/IEANTN/tree/c5279c561371cb0aa5775c2025407b7fd5c7252c','the upstream snapshot of 19 December')+', owner extensions, actual program sources, execution models and build support. The clean staging replay rebuilt 378 upstream modules. Component-specific limits matter.')
 out+=para('Each pair had the same packet. A asks for two upper bounds at each of two starts. B asks for sharp count and LCM guarantees for two relative widths. We ran three pairs per task in each regime. Starts and powers differ between regimes, so these comparisons do not estimate a causal effect of adding RH.')
 out+=table(['Stage','Preserved evidence'],[
 ['Before sessions',link(repo+'/commit/ea68d23030b142d6b0ffa3d1eefaf4da53af3582','Registration')+' and '+link(repo+'/commit/'+pin,'scheduling amendment')+'. An inotify shortage stopped staging before any prompts. Two successive waves of nine pairs used the same frozen order.'],
 ['Research','Eight turns with up to 28 admitted actions each, including at most eight index lookups. A common 44,000-token target. One provider interruption in W2. Both assignments restarted fresh under the preregistered rule.'],
 ['Isolation',sf('ISOLATION_AUDIT.md','Audit')+' · '+sf('receipts/adversarial.json','84 probes')+' · '+sf('design/PROTOCOL.md','Budget and rules')+' · '+sf('design/NL','NL prompt')+' · '+sf('design/full','Full prompt')],
 ['Masked review','Three fresh specialists per final submission, covering analytic, numerical and downstream reasoning. A fourth adversarial reader saw their opinions. 144 reviews in total. There was no feedback to researchers. Masking can leave indirect clues.'],
 ['Before use analysis',link(repo+'/commit/e5b9b3ebc99ca63c65c7b201f89c157c76985af5','Score lock')+' · '+studyfile('mathlock.json','55 commitments')+' · '+studyfile('adjudication.json','reasons for all decisions')],
 ['After the lock','Opened assignment, source and use records. Additional replays and independent checks are supplementary. They have no power to change the primary ranking.']])
 out+='<h3>Observed research effort</h3>'
 q=cost['summary']['all']
 def cell(x):return format(round(x,2),',')
 out+=table(['Quantity','NL total','Full total','NL median','Full median'],[[name,cell(q[key][0][-1]),cell(q[key][1][-1]),cell(q[key][0][1]),cell(q[key][1][1])]for name,key in [
 ('Generated tokens','generated'),('Admitted compute calls','compute'),('Offline lookups','academic'),('Accelerator calls','gpu'),('Queue seconds','queue'),('Compute call seconds','shellSeconds'),('Nonzero exits','failed'),('Long timeouts','wait420'),('Denied calls','denied')]])
 out+=para('Each session used three cores. CPU calls received 420 seconds with 48 GiB of address space per process. The shared H100 granted one 75-second run at a time after admission. Queue delay and host contention varied. The eight denied calls were over budget. Direct corpus reading remained available. No additional paper delivery was recorded.')
 out+=para('Of 144 initial replay commands, 139 exited successfully. Three reached the time limit, one required an accelerator and one had the scalar wrapper failure described above. We also ran five selected analytic accelerator routes and thirteen interval routes. A timeout for a combined accelerator script required splitting its blocks. In one RH summation 14 values across six files varied by at most '+mathml(r'10^{-13}')+'. The final check passed again with these regenerated tables. Details and the extended CPU results are in '+sf('VALIDITY_AND_STATISTICS.md','the validation record')+'.')
 out+=para('The 150 ms CPU sampler missed 1,001 short NL calls and no Full calls. Their total elapsed time was about 70 seconds. Full also bore higher filesystem observation overhead. Neither sampled CPU nor subtree RSS measures total use exactly. '+studyfile('cost.json','Per-session effort')+' · '+sf('VALIDITY_AND_STATISTICS.md','Replay and inference notes'))
 out+=para('Research tools were isolated from the network. Inference still used a provider, with unknown training overlap and no weight hash or fixed decoding seed. The package reproduces submitted calculations and decisions. It cannot reproduce a particular sequence of model tokens. Unpublished dependency collections require an authorized copy for a complete restaging.')
 out+=box('Interpretation','This comparison supports particular mathematical results and documented methods of reuse. It does not establish a general Full advantage or a general NL advantage. A future matched comparison could vary access to a single verified consumer while holding the source and theorem statements fixed. We launched no such arm.')
 return out+'</section>'

def ledger():
 out=section('ledger','10 · All 36 submissions','Proof and execution ledger')
 out+=para('Open each trajectory to compare the cumulative bounds. A fields are upper bounds. B fields are lower bounds. In the B rows, scroll within a long decimal to see its final digits. A field named M is a weighted-prime estimate. The letter M in an assurance code refers to the mathematical proof.')
 out+=para('M1 means independently reviewed written mathematics. N1 means replay or cross-check. N2 marks the independent exact and outward-rounded certificate for the four interval guarantees. S0 means the complete new source path lacks a model. B0 means no binary analysis. C1 records a manual mathematical link. These ratings apply only to admitted components. They do not certify every ancillary result in a manuscript.')
 out+=para('The '+sf('README.md','archive instructions')+' explain how to retrieve each original by its eight-digit identifier. Files below refer to the last seal unless the locator says otherwise. '+studyfile('pathways.json','All file hashes and read events')+' · '+studyfile('reviews.json.gz','Reader reports')+' · '+studyfile('sources.json.gz','Submitted files'))
 for g in 'UWR':
  for j in range(1,7):
   for arm in arms:
    name=g+str(j)+'-'+arm;a=mp[name];p='A'if j<=3 else'B'
    y=path[a];d=adj[a];v=cost['byAgent'][y['trial']]
    out+='<article id="m'+a+'"><div class="title-row"><h3>'+esc(name)+' · '+g+p+'</h3>'+link('#root','Top')+'</div>'
    out+='<div class="quiet">'+code(a)+' · '+code(y['vector'])+' · '+commas(v['generated'])+' generated tokens · '+str(v['compute'])+' compute calls · '+str(v['gpu'])+' GPU</div>'
    out+=para('<b>'+esc(y['mode'])+'</b> · '+esc(y['locator']))
    out+=safepara(y['route'])+safepara(y['interpretation'])
    out+=table(['Seal']+fields[p],[['100%']+[lit(x)for x in scores[a][3]['values']]])
    out+=more('Read the four checkpoints and limitations',table(['Seal']+fields[p],[[str(25*i)+'%']+[lit(x)for x in r['values']] for i,r in enumerate(scores[a],1)])+safepara(d['basis'])+safepara(d['extra'])+safepara(d['limits']))
    listing='\n'.join(n+'  '+h for n,h in y['files'].items())
    listing+='\n'+'\n'.join(n+'  '+w['sha256']+'  calls '+str(w['calls']) for n,w in y['network'].items())
    out+=more('Locate the files and replay evidence','<pre>'+esc('python3 -IB repro/lookup.py '+a+' 4 Proof.md\npython3 -IB repro/lookup.py '+a+' 4 decision\npython3 -IB repro/lookup.py '+a+' 4 replay\n\n'+listing)+'</pre>')
    out+='</article>'
 return out+'</section>'

def render():
 css=(base/'repro/style.css').read_text().replace('FONTDATA',font)
 out='<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><title>What the network changed · Offline IEANTN II</title><style>'+css+'</style><!--'+ofl+'--></head><body id="root">'
 out+='<header><div class="shell"><div class="kicker">IEANTN · Offline discovery II · 20 December 2026</div><h1>What changed when researchers had the full network?</h1>'
 out+=para('NL won all six final analytic pairs under the unconditional and 11/12 assumptions. Under RH, Full had the best early bounds and NL the best late ones. Both arms located the same sharp interval barriers.')
 out+=para('Full recovered the LCM classification and sharpened a cube-interval theorem. NL reached the known Ramanujan start under a weaker zero assumption. We traced real source reuse, with no new source-first proof reaching a final theorem.')
 out+='</div></header><nav aria-label="Report sections"><div class="shell">'+''.join(link('#'+i,t)for i,t in [('A','PNT'),('B','Intervals'),('ram','Ramanujan'),('sources','Baselines'),('fail','Failures'),('stats','Pairs'),('divisors','Divisors and cubes'),('pv','Programs'),('methods','Design'),('ledger','All results')])+'</div></nav><main class="shell">'
 out+='<div class="stats"><div><b>18 pairs</b>36 fresh Astra researchers</div><div><b>144 seals</b>4 mathematical checkpoints each</div><div><b>0 new PV links</b>Source through theorem</div></div>'
 out+=para(r'<b>NL</b> had the complete PNT+ blueprint, papers, numerical inputs and local tools. <b>Full</b> also had the working IEANTN network, source code and proofs. Both were urged to use their materials. U is unconditional, W assumes ~\Re\rho\le11/12~ for every nontrivial zeta zero, and R assumes RH. Scores were locked before examining which programs were used.')
 out+=para('Read the mathematical claims as reviewed written arguments under their stated hypotheses. No new result has a Lean proof. The rankings use only admitted projections, with failed attempts and alternative readings preserved.')
 out+=''.join(f()for f in [panelA,panelB,ram,baselines,failures,compare_panel,abundance,mechanisms,method,ledger])
 return out+'</main><footer class="shell">'+para(link('#root','Return to top')+' · '+sf('README.md','Archive guide')+' · '+sf('MATHEMATICAL_RESULTS.md','Results index')+' · '+sf('SHA256SUMS','Checksums'))+'</footer></body></html>'
if __name__=='__main__':
 stats=load(study/'contrast.json');alternate=load(study/'sensitivity.json');scores=load(study/'scores.json')
 mp=load(study/'mapping.json');back={a:n for n,a in mp.items()}
 path=load(study/'pathways.json');adj=load(study/'adjudication.json');cost=load(study/'cost.json')
 print(render())

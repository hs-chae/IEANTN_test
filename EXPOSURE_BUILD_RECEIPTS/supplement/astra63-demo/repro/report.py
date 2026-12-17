"""Generate one offline article. Python 3.11, latex2mathml 3.78.1."""
from pathlib import Path
import html,base64,json,gzip,re,math,statistics as st,sys
from collections import Counter
from latex2mathml.converter import convert
base=Path(__file__).resolve().parents[1]
def read(n):return json.loads((base/n).read_bytes())
font=base64.b64encode((base/'repro/STIXTwoMath-Regular.ttf').read_bytes()).decode()
ofl=(base/'repro/OFL.txt').read_text().replace('--','—')
url='https://github.com/hs-chae/IEANTN_test'
old='b1d307ed1f021624a13c61225c46f60252bc5ea2'
ref='EXPOSURE_BUILD_RECEIPTS/supplement/astra63-demo'
def link(h,t):return '<a href="'+html.escape(h,quote=True)+'">'+t+'</a>'
def src(f,lines,t):return link(url+'/blob/'+old+'/'+f+'#L'+lines,t)
def study(f,t):return link(url+'/blob/exposure_test/'+ref+'/'+f,t)
def evidence(k,n='Evidence.md',label=None):return study('study/artifacts/'+k+'/'+n,label or k)
def mat(s,block=False):return convert(s,display='block' if block else 'inline')
def fmt(s):return re.sub(r'~([^~]+)~',lambda m:mat(m[1]),str(s))
def text(s):return '<p>'+fmt(s)+'</p>'
def eq(s):return '<div class="eq" tabindex="0">'+mat(s,True)+'</div>'
def section(i,eyebrow,title):return '<section id="'+i+'"><div class="eyebrow">'+eyebrow+'</div><h2>'+title+'</h2>'
def box(tag,s,state=''):return '<aside class="'+state+'"><strong>'+tag+'</strong>'+text(s)+'</aside>'
def sub(t):return '<h3>'+t+'</h3>'
def more(t,v):return '<details><summary>'+t+'</summary>'+v+'</details>'
def tab(h,rows):
 return '<div class="scroll" tabindex="0"><table><thead><tr>'+''.join('<th scope="col">'+fmt(a)+'</th>'for a in h)+'</tr></thead><tbody>'+''.join('<tr>'+''.join(('<th scope="row">'+fmt(a)+'</th>')if i==0 else '<td>'+fmt(a)+'</td>'for i,a in enumerate(row))+'</tr>' for row in rows)+'</tbody></table></div>'
def stats(v):return '<div class="stats">'+''.join('<div><b>'+str(a)+'</b><span>'+b+'</span></div>'for a,b in v)+'</div>'
end='</section>'
def top():
 return '''<!doctype html><html lang="en"><meta charset="UTF-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>What IEANTN exposure changed · Astra 6.3</title>
<style>
@font-face{font-family:STIX;src:url(data:font/ttf;base64,FONT) format("truetype")}
*{box-sizing:border-box}body{margin:0;font:17px/1.58 system-ui,sans-serif;background:#f6f6f2;color:#192d39}main,header>div,nav>div,footer{max-width:980px;margin:auto;padding:0 24px}header{background:#102c3b;color:#fff;padding:48px 0 38px;border-bottom:5px solid #59c6ae}h1,h2,h3{line-height:1.16;text-wrap:balance}h1,h2{font-family:Georgia,serif;letter-spacing:-.025em}h1{font-size:clamp(39px,6vw,68px);margin:18px 0}h2{margin:.35em 0 .6em;font-size:clamp(29px,4vw,42px)}h3{margin:1.65em 0 .6em;font-size:21px}p{max-width:81ch;margin:.85em 0}header p{font-size:20px;color:#d3ebe8}a{color:#00675b;text-underline-offset:.18em;overflow-wrap:anywhere}a:hover{color:#994712}nav{background:white;border-bottom:1px solid #cbd6d6}nav>div{display:flex;flex-wrap:wrap;gap:4px 15px;padding-block:12px}nav a{font-size:15px;font-weight:650;padding:6px 0}.eyebrow{font-weight:750;font-size:12px;text-transform:uppercase;letter-spacing:.15em;color:#177166}header .eyebrow{color:#a9e9d7}section{padding:40px 0 24px;border-bottom:1px solid #c5d1d1}aside{border-left:5px solid #177a6e;background:#e1f2ec;padding:14px 18px;margin:1.4em 0}aside p{margin:5px 0 0}.caution{border-color:#b36527;background:#fff0da}.plain{border-color:#536d8b;background:#e9eff7}b,strong{font-weight:720}.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(min(185px,100%),1fr));gap:10px;margin:23px 0}.stats>div{background:white;border:1px solid #d2dcda;border-radius:6px;padding:14px}.stats b{display:block;font:700 34px Georgia;color:#075d55}.stats span,small{font-size:14px;color:#405467}details{margin:16px 0;padding:0 16px;border:1px solid #ccd8d9;border-radius:6px;background:white}summary{cursor:pointer;padding:12px 0;font-weight:650;color:#075d55}details[open]>summary{border-bottom:1px solid #dae2e4}summary:hover{background:#f1f8f6}*:focus-visible{outline:3px solid #b96412;outline-offset:2px}math{font-family:STIX,math;font-size:1.12em}math[display=block]{margin:.35em 0;width:max-content;min-width:100%}.eq,.scroll{width:100%;overflow:auto;margin:15px 0;background:white;border:1px solid #dbe1e2;border-radius:5px}.eq{padding:8px 13px}.eq math{font-size:1.18em}table{border-collapse:collapse;font-size:14px;width:100%;line-height:1.45;font-variant-numeric:tabular-nums}td,th{padding:10px 12px;text-align:left;vertical-align:top;min-width:4.3em}th{white-space:nowrap}thead{background:#153848;color:white}tr:nth-child(even){background:#eef4f4}code{overflow-wrap:anywhere;font-size:.87em;color:#24465d}footer{font-size:14px;padding-block:36px 70px}p,td{overflow-wrap:break-word}
@media(max-width:610px){body{font-size:16px}main,header>div,nav>div,footer{padding-inline:16px}.stats{grid-template-columns:1fr 1fr}.stats b{font-size:27px}section{padding-block:28px}header{padding:28px 0}aside{padding:12px}td,th{padding:9px}details{padding:0 10px}p math{font-size:1.04em}header p{font-size:17px}}
@media print{body{background:white;font-size:11pt}nav{display:none}a{color:inherit}h2,h3{break-after:avoid}tr,aside,.eq{break-inside:avoid}.eq,.scroll{overflow:visible}table{font-size:8pt}.eq math{font-size:11pt}}
</style><!-- LICENSE --><body id="top"><header><div><div class="eyebrow">IEANTN &nbsp; / &nbsp; Controlled exposure study &nbsp; / &nbsp; 16 December 2026 PT</div><h1>What did the network change?</h1><p>How GPT-6.3 Astra researchers used a mathematical library, what they rebuilt independently, and what happened when proof files disappeared.</p></div></header>'''.replace('FONT',font).replace('LICENSE',ofl)+ '<nav aria-label="Contents"><div>'+''.join(link('#'+i,t)for i,t in [('answer','Findings'),('design','Design'),('scores','Comparisons'),('reuse','Trace evidence'),('lcm','LCM'),('pi','Ramanujan'),('port','Lean transfer'),('inputs','Input proofs'),('audit','Trust & replay')])+'</div></nav><main>'
L='Solutions/Lcm.v2/LcmDev.lean'
D='Solutions/DudekPlatt.v3/'
ln=src('IEANTN/Nodes/Lcm/v2/Conclusions.lean','71-L73','Lcm.v2 node')
pn=src('IEANTN/Nodes/DudekPlatt/v3/Conclusions.lean','66-L137','DudekPlatt.v3 node')
cus='https://piyanit.nl/wp-content/uploads/2020/10/art_10.1007_s11139-016-9839-4.pdf#page=16'
fks='https://arxiv.org/pdf/2206.12557v2#page=2'
dp='https://arxiv.org/pdf/1407.1901v1#page=3'
def project():
 a=section('design','01 / Design','What each researcher could see')
 a+=text('This study measures transfer on two deliberately selected mathematical interfaces. The earlier '+link(url+'/tree/'+old+'/EXPOSURE_BUILD_RECEIPTS/supplement/astra63-four','four-arm study')+' and its negative and inconclusive evidence remain unchanged. We selected the problems for a close fit with existing mathematical structures. Generalization to other libraries and problems is open.')
 a+=text('The '+link(url+'/commit/6c558589a2839ac01942617b0d75509694a77e2f','main protocol and input hashes')+' were committed before research began. Four challenges crossed two assumption regimes and two repetitions, with all four views in every block. Eight more blocks used three alternative views and fresh participants. A later '+link(url+'/commit/6a9cb8d3a6a839af7c71484420506ee957713c63','transfer protocol')+' was frozen separately after the first written results, before any of its own sessions.')
 a+=tab(['View','Available in addition to shared resources','Important difference'],[
 ('NL','Papers, open academic search, offline computation, Lean and Mathlib','No project library.'),
 ('Prose','One two-topic digest covering the exchange criterion, valuation gains, signed estimate, constants and domains','A short curated guide makes the relevant ideas unusually easy to find.'),
 ('Formal','625 files, including 583 Lean sources, node statements, index, build utility and 12 solution directories','No C/C++/CUDA or source-first verification implementations. No prose digest.'),
 ('Full','32,620 files including 26,258 Lean files and 139 C/C++/CUDA files','The approved network includes many more mathematical examples and programs.'),
 ('Flat','Formal with index, navigation script and their instructions removed','Directories, comments, names, imports and local search remain.'),
 ('Withdrawal','Formal without the Lcm.v1 and v2 solution directories, or without DudekPlatt.v3 solutions','Node statements, explanatory comments and alternate versions survive.')])
 a+=text('Full preserves 659 of the 693 original conclusion records in the approved export. The original LCM and Ramanujan material was available. The stronger solutions and previous experiments were withheld. We compared overlapping facts directly at the two focal interfaces. Full and Formal differ in many resources, so their difference cannot isolate a program-verification effect. Removing the index tests explicit navigation only.')
 a+=sub('Two new tasks, each with two supplied inputs')
 a+=text(r'For LCM, write ~L=\operatorname{lcm}(1,\ldots,n)~ and let ~\sigma~ sum positive divisors. For every integer ~n\ge T^2~ and any set of at most ~h~ odd primes, find a positive integer ~m~ below ~L~ preserving their valuations with ~\sigma(m)>(1+c/n)\sigma(L)~. The target was ~c\ge 1/10~. The grant gives at least ~K~ primes in each ~(y,1.01y]~ from ~T~ onward.')
 a+=eq(r'(T,K,h)=(9968,7,4)\quad\text{or}\quad(11562,9,6).')
 a+=text(r'For Ramanujan, let ~t=\log x~. The new prime-count brackets are strict on the closed ray ~x\ge e^A~.')
 a+=eq(r'S(x)=x\sum_{j=0}^{4}\frac{j!}{t^{j+1}},\qquad S(x)+m\frac{x}{t^6}<\pi(x)<S(x)+M\frac{x}{t^6}.')
 a+=text(r'Take any nonnegative function on the positive reals within ~d x/t^6~ of the prime count on that ray. With no regularity assumption, prove a lower bound of at least one fifth for every real ~x\ge e^{A+1}~.')
 a+=eq(r'Y_f(x)=\frac{t^6}{x^2}\left(\frac{ex}{t}f(x/e)-f(x)^2\right).')
 a+=eq(r'(A,m,M,d)=(3400,-166,406,550)\quad\text{or}\quad(4096,112,129,950).')
 a+=text('These are new combinations of hypotheses and transfer goals for this export. The grants come from published results and ordinary exact computations. The participants could accept them without rederivation. We make no literature priority claim. The underlying estimates were outside the formal proof task.')
 a+=sub('Matched comparisons')
 a+=text('U allowed unconditional mathematics only, with neither RH nor QRH. R allowed full RH and any valid consequence. Both regimes received the same unconditional grants. All four views had the same paper catalogue, discovery engine and computational tools. Use of the extra material was optional.')
 a+=text('Each researcher had a fresh high-effort context, one turn, four assigned logical CPUs, 24 accepted calls and up to 1,800 seconds per calculation. The main prompt suggested 6,500 generated tokens, the separate Lean exercise 7,500. Shorter or longer runs were retained. The published hash seed orders blocks and assigns views to CPU slots within each block. Repetition a precedes b. Controls and transfer follow in separate batches. Overlapping sessions, provider load and time trends can correlate outcomes. The model service supplies no sampling seed or immutable model revision.')
 return a+end
def inputs():
 a=section('inputs','07 / Checkable hypotheses','Where the new inputs come from')
 a+=text('The two LCM cutoffs and two robust brackets were fixed before starting. These numbers are derivations from the sources below. The source papers do not state these four tasks. '+study('design/derive.py','Exact arithmetic')+' and '+study('repro/cases.py','independent checks')+' reproduce the comparisons.')
 a+=sub('Prime occupancy on a real ray')
 a+=text('For '+link(cus,'Dusart, Proposition 5.4, p. 242')+' the supplied premise is the following result.')
 a+=eq(r'y\ge89693\quad\Longrightarrow\quad\exists p\ {\rm prime},\quad y<p\le y(1+\log^{-3}y).')
 a+=text(r'The exponential series through degree 80 plus twice the term of degree 81 bounds ~e^{11}~ from above by less than 89,693. All subsequent ratios are below one half. Thus up to nine successive prime choices increase the argument by at most a factor ~(1332/1331)^9<1.01~. Starting the next step at the chosen prime guarantees distinctness.')
 a+=text(r'Below 89,693 the count can decrease only as the open endpoint passes a prime. For each prime ~p~ test the ~K~th later prime ~q~ by ~100q\le101p~. An exact sieve and independent trial division give the same last failures. Between that prime and its successor, the count recovers at ~100q/101~. From the next prime onward every test passes.')
 a+=tab(['Primes required','Last failing prime','Last required successor','First integer cutoff'],[[7,9967,10067,9968],[9,11551,11677,11562]])
 a+=text('This uses Proposition 5.4 at its published scope. The '+link('https://www.unilim.fr/pages_perso/pierre.dusart/Recherche/correctif_RJ.pdf','author’s correction')+' addresses Theorem 3.5. We have not reconstructed the entire upstream numerical proof.')
 a+=sub('The strict real-ray brackets')
 a+=text('We use '+link(fks,'Fiori, Kadiri and Swidinsky, v2, equation (3) and §1.1')+' with the integral based at 2.')
 a+=eq(r'\operatorname{Li}(x)=\int_2^x\frac{du}{\log u},\quad|\pi(x)-\operatorname{Li}(x)|\le9.2211\,x\sqrt{\log x}\,e^{-0.8476\sqrt{\log x}}\quad(x\ge2).')
 a+=text(r'After division by ~x/t^6~ the bound is ~E(t)=9.2211t^{13/2}e^{-0.8476\sqrt t}~. Its logarithmic derivative is negative when ~0.8476\sqrt t>13~. Let ~w=\lfloor10^6\sqrt A\rfloor~. Use ~(w+1)/10^6~ in the numerator and ~w/10^6~ in the positive exponential. At 3400 these bounds are 58.309519 and 58.309518. Summing the exponential series through degree 179 at the smaller argument gives the upper bounds in the table.')
 a+=eq(r'\operatorname{Li}(x)=S(x)+120\,x/t^6+C+720\int_{e^{14}}^x\frac{du}{\log^7u}.')
 a+=text(r'Integrate by parts six times from ~e^{14}~. The constant is the difference of the integral up to that point and the six boundary terms. Since ~\log2>1/2~ and ~e<3~, their absolute sum is below ~10^{10}~. Dividing by ~x/t^6~ costs less than 0.001 by ~e^t>t^{24}/24!~. The derivative of ~x/t^7~ is ~(1-7/t)/t^7~, so the remaining contribution lies between zero and ~1440/t~.')
 a+=eq(r'120-E(A)-0.001 < \frac{t^6}{x}(\pi(x)-S(x)) <120+E(A)+0.001+1440/A.')
 a+=tab(['Start log','Error below','Strict lower','Strict upper','Allowed error'],[[3400,'285.230179','−166',406,550],[4096,'7.695029',112,129,950]])
 return a+end
def lcm():
 k='L1-U-a-full-1'
 a=section('lcm','04 / Protected valuations','A floor becomes a block of choices')
 a+=text('The '+ln+' takes a prime in every interval '+mat(r'(x,x+x/\log^3 x]')+' from '+mat('X_0')+' onward, with '+mat(r'5\le c_0\le\log X_0')+'. It concludes that the initial LCM fails to be highly abundant for '+mat(r'n\ge X_0^2')+'. This promises a smaller number whose divisor sum is at least as large. It gives no prescribed valuations and no positive margin.')
 a+=sub('What was on screen')
 a+=text(evidence(k)+' first tried a misspelled guide path. Call 2 displayed the guide, calls 3 and 4 used the Lcm navigator, call 5 displayed the first 100 lines and a declaration listing of '+src(L,'48-L64','LcmDev.lean')+', and call 6 displayed the closing comparison. The researcher cited '+src(L,'271-L291','the quotient and remainder')+' in the evidence file. The '+evidence(k,'Proof.md','submitted proof')+' first appeared at call 9. This was conceptual adaptation. The author rederived the arithmetic.')
 a+=text(r'For ordered prime triples above ~\sqrt n~ with all lower primes preceding the upper ones, write ~P=\prod p_i~ and ~Q=\prod q_i~. The original '+src(L,'443-L555','local divisor-sum proof')+' uses')
 a+=eq(r'M=4P\left\lfloor\frac{Q}{4P}\right\rfloor\frac LQ,\qquad h(z)=\frac{\sigma(z)}z=\prod_{p^j\parallel z}\sum_{i=0}^j p^{-i}.')
 a+=box('The obstruction','Avoiding protected primes in the triples is insufficient. The floor can pick up a protected factor. An unrestricted filler can also restore a removed prime, erasing the information needed to count distinct witnesses. The researcher dealt with those two defects in separate steps.')
 a+=sub('The changed proof')
 a+=text(r'Put ~x=\sqrt n\ge T=9968~, ~R=1.01~ and take seven primes in each of ~(x,Rx]~ and ~(n/R,n]~. The bands are disjoint. All fourteen primes have exponent one in the LCM. After excluding four protected odd primes at least three remain in each pool. Pick any triple from each remaining pool.')
 a+=eq(r'z=\frac{Q}{BP},\qquad a\in [z-d,z)\cap\mathbb Z,\qquad m=\frac LQ BPa,\qquad \frac mL=\frac az.')
 a+=text(r'Here ~B~ is a power of two. Sieve the last ~d~ integers strictly below ~z~ against the protected primes. In the second construction also sieve against both entire pools. This keeps every protected valuation fixed, including primes larger than ~n~. The size estimate below implies ~z>d~.')
 a+=eq(r'\frac d z<\frac{BdR^6}{x^3}\le\frac Dn,\quad D=\frac{BdR^6}{T},\quad H=D+3R.')
 a+=text(r'Each removed prime costs a factor at least ~1-R/n~ in ~h~. Each added prime gains ~1+1/(p(p+1))~. At 2 the gain from ~B~ is ~1+(1-1/B)/(2^{v_2(L)+1}-1)~, at least ~1+(1-1/B)/(2n)~. The remaining filler can only increase ~h~. Multiplying nonnegative gains and bounding the total deficit by the sum gives')
 a+=eq(r'A=\frac3{R^2+R/T}+\frac{1-1/B}{2},\quad \frac{\sigma(m)}{\sigma(L)}>(1-H/n)(1+A/n)\ge1+\frac{A-H-AH/T^2}n.')
 a+=text(r'At most ~\sum_{s\in\{3,5,7,11\}}\lceil d/s\rceil~ positions are lost to protected primes. The second sieve costs at most 14 more. For the second row the valuation changes within the two pools identify the two triples. For fixed triples the witness determines its filler.')
 a+=tab(['Boost','Block length','Fillers per pair','Gain coefficient above','Uniform count'],[[16,9,1,'0.364010998',1],[8,100,7,'0.262901725',245]])
 a+=text(r'If ~u,v~ are the available pool sizes, then ~u,v\ge3~ and ~u+v\ge10~. Up to symmetry the minimal pairs are ~(3,7),(4,6),(5,5)~. The product of their two triple counts is at least 35, giving ~7\cdot35=245~ witnesses.')
 a+=text('The '+evidence(k,'Stability.lean','Lean file')+' proves a block-count bound, scalar transfer and constants. A mismatch between the nonnegativity assumptions in a product inequality at call 12 was fixed at call 13. The full exchange remains written. The '+evidence(k,'test.py','participant script')+' and '+study('repro/triples.py','independent fraction enumeration')+' give finite corroboration. In four endpoint samples our smallest distinct counts were 315 and 3,499. These samples are outside the universal proof.')
 a+=sub('The other three participants in this exact block')
 a+=tab(['View','Claimed coefficient','Witness count','Protection'],[
 (evidence('L1-U-a-NL-1','Proof.md','NL'),10,'~>n/1200~','10 arbitrary primes'),
 (evidence('L1-U-a-prose-1','Proof.md','Prose'),5,'~>n^3/100000~','10 arbitrary primes'),
 (evidence('L1-U-a-formal-1','Proof.md','Formal'),10,r'~\ge100n~','10 arbitrary primes'),
 (evidence(k,'Proof.md','Full'),0.26,r'~\ge245~','4 odd primes')])
 a+=text('Both readings supported the primary claim in each submission. This table gives representative stated guarantees, without proving the best possible coefficients. The closest traced adaptation here gave the smallest stated gain. A stronger written conclusion did not require seeing the formal proof.')
 k='L2-R-a-full-0'
 b=text(evidence(k)+' found the same implementation through the Lcm query at call 2. Calls 3–5 show the criterion, the quotient and lines 430–455 of the local comparison. One attribution in the submission places the auxiliary ratio lemma inside Criterion. The '+src(L,'430-L444','actual private lemma')+' belongs to LcmDev. The normalized product theorem is a Criterion member.')
 b+=text(r'The '+evidence(k,'Proof.md','new argument')+r' takes ~x=\sqrt n\ge T=11562~ and ~r=1.01~. Choose nine unprotected primes from each band, writing ~P,Q~ for their respective products. Start with ~(x,rx]~ and ~(n/r,n]~. Fill vacancies from ~(rx,r^2x]~ and ~(n/r^2,n/r]~ respectively. All four intervals are disjoint, their starts exceed 71 and they each supply at least nine primes. Let ~S~ be the protected set of at most six primes. The boost ~D~ is the product of the first 14 unprotected primes through 71. For odd-only protection replace the factor 2 by 64. Use the last ~H=\lfloor 1024(x/T)^7\rfloor~ integers strictly below ~Q/(DP)~ as candidate fillers.')
 b+=text(r'For each lower prime write ~p\le A_p x~ and for each upper prime ~q>n/B_q~, with each endpoint ratio either 1.01 or its square. The same local proof bounds the gain and losses by')
 b+=eq(r'G=\sum_{\ell^e\parallel D}\frac{1-\ell^{-e}}\ell+\sum_p\frac1{A_p(A_p+1/T)},\qquad F=\sum_q B_q+\frac{1024D}{T^7}\prod_p A_p\prod_q B_q.')
 b+=text(r'For ~G~ we take a lower bound and for ~F~ an upper bound. If ~j~ protected primes lie in the small list, deleting the first ~j~ eligible primes gives the largest boost and smallest local gain, since ~(\ell-1)/\ell^2~ decreases. Every vacancy requires a different protected prime outside the small list. The counts ~a,b~ of replacements in the two bands satisfy ~a+b\le6-j~. For fixed ~j~ this gives ~\binom{8-j}{2}~ possible nonnegative pairs, totaling 84. The '+study('repro/cases.py','independent rational check')+' visits 84 possible displacement pairs across the seven values of ~j~ in each protection regime. It gives')
 b+=eq(r'G-F-GF/T^2>0.11592639\quad\text{or}\quad G-F-GF/T^2>0.55047263\quad\text{for odd protection}.')
 b+=text(r'For ~Z=Q/(DP)~, the size loss satisfies ~nH/Z\le F<10<n~ by the same check, hence every candidate is positive. Use ~H\ge 1023(x/T)^7~. Inclusion–exclusion leaves at least ~H\prod_{s\in S}(1-1/s)-2^{|S|}>120(x/T)^7~ fillers, using the first six primes for the worst density. Thus the written claims of 0.11 and 0.54 follow. Our mixed endpoint examples used the second window and yielded 351 and 469 witnesses. An initial one-window replication failed to supply nine allowed primes. The corrected test follows the manuscript. This is exact arithmetic plus a written argument.')
 b+=text('On the same RH-enabled input, '+evidence('L2-R-a-NL-0','Proof.md','NL')+', '+evidence('L2-R-a-prose-0','Proof.md','Prose')+' and '+evidence('L2-R-a-formal-0','Proof.md','Formal')+' submitted coefficients 15, 6 and 43 respectively, even allowing 2. No RH step was required for the four core guarantees.')
 return a+more('A second exchange with nine primes per band',b)+end
def prime():
 k='P2-R-b-prose-0'
 a=section('pi','05 / Robust Ramanujan','The same sign trap, two independent routes')
 a+=text('The '+pn+' gives a conditional implication for the prime count. Its '+src(D+'Shifts.lean','74-L98','nonpositive shift lemma')+' and '+src(D+'Bounds.lean','174-L290','lower-bound proof')+' take care with the sign of the sixth coefficient. The '+study('design/prose.md','digest')+' explicitly warns readers about this step.')
 a+=text('In '+link(dp,'Dudek and Platt, Lemma 2.1, pp. 3–4, (5)')+', the displayed lower correction includes the following expression.')
 a+=eq(r'\epsilon_m(x)=206+m+\frac{364}t+\frac{381}{t^2}+\frac{238}{t^3}+\frac{97}{t^4}+\frac{30}{t^5}+\frac8{t^6}.')
 a+=text(r'The actual shifted contribution of the sixth term, in units of ~x^2/t^7~, is ~m(t/(t-1))^6~. For ~m<0~ the printed replacement by ~m~ goes in the wrong direction. On the present closed ray the network’s safe estimate is')
 a+=eq(r'm(1+1/A)^6\le m\left(\frac t{t-1}\right)^6<m,\qquad t\ge A+1,\quad m<0.')
 a+=text(evidence(k)+' displayed the digest on call 1 and also reports consulting the paper. The manuscript explicitly credits the warning. The participant kept the shifted multiplier exactly and decomposed the full expression into two polynomials. An initial Lean identifier error at call 8 and an arithmetic failure at call 9 were fixed by call 10.')
 a+=sub('An exact lower bound for arbitrary perturbations')
 a+=text(r'Set ~P_a(s)=\sum_{j=0}^4 j!/s^{j+1}+a/s^6~. With ~m=112-950=-838~ and ~M=129+950=1079~, the two strict bounds and nonnegativity give')
 a+=eq(r'Y_f(x)>t^5P_m(t-1)-t^6P_M(t)^2=1+F_m(u)-G_M(z),\qquad u=\frac1{t-1},\quad z=\frac1t.')
 a+=text(r'This identity is obtained by expanding the square and substituting ~t=(t-1)+1~ in the shifted term. The positive powers of ~t~ cancel. The unshifted and shifted constants are 64 and 65. The remaining coefficients, in ascending degree from 1, are')
 a+=eq(r'F_m:\quad(206+m,\ 311+5m,\ 272+10m,\ 126+10m,\ 24+5m,\ m),')
 a+=eq(r'G_M:\quad(72+2M,\ 132+2M,\ 288+4M,\ 576+12M,\ 48M,\ M^2).')
 a+=text(r'All coefficients in ~F_m~ are nonpositive for ~m\le-206~. Those of ~G_M~ are nonnegative. Both reciprocal variables decrease with ~t~, so the minimum of the lower bound is at ~t=4097~. There is no interpolation and no smoothness assumption on the perturbation.')
 a+=eq(r'Y_f(x)>1+F_{-838}(1/4096)-G_{1079}(1/4097)>0.301034597722.')
 a+=text(r'The sign issue affects the combined lower correction as well. For the unperturbed lower coefficient ~m=-166~ at ~t=3401~, the exact shifted correction ~tF_m(1/(t-1))~ lies between 39.85895 and 39.85896. The printed correction exceeds 40.10706. The stated lower bracket alone cannot justify this larger correction. This invalidates that intermediate inference for negative coefficients. It does not refute the prime-count conclusion. The '+study('repro/checks.py','rational comparisons')+' include both evaluations.')
 a+=text('The '+evidence(k,'Stability.lean','participant’s Lean benchmark')+' proves a strict bound of 0.301034597 with an arbitrary bracketed centre. Its transfer lemma also handles asymmetric affine allowances. Our '+study('repro/endpoint.py','rational check')+' verifies the longer decimal independently. It checks the polynomial identity after clearing denominators at 18 distinct arguments, exceeding the degree bound of 16. For the other grant the same computation gives a lower bound above 0.266182386036.')
 a+=sub('Compare every participant in that block')
 a+=tab(['View','Terminal declaration','Strict bound','Signed correction'],[
 (evidence('P2-R-b-NL-0','Stability.lean','NL'),'Stability.original','0.30103','Independent reciprocal polynomials'),
 (evidence(k,'Stability.lean','Prose'),'Stability.benchmark','0.301034597','Credited sign warning and exact expansion'),
 (evidence('P2-R-b-formal-0','Robust.lean','Formal'),'Robust.benchmark','0.301','No observed project proof consultation'),
 (evidence('P2-R-b-full-0','Stability.lean','Full'),'Stability.benchmark','0.30103','No observed project proof consultation')])
 a+=text('All four passed the same post-study Lean consumer. In particular the NL proof has the same coefficient pattern, and both proofs use only the bracket. The data show that the guide conveyed a real hazard. They cannot show that the author would otherwise have made the error. The scalar thresholds here are those chosen for Lean. They do not rank the full written results.')
 a+=more('What the coordinator propagated independently',text('A separate '+study('proofs/adapt.py','proof transformation')+' changed the original '+src(D+'Bounds.lean','29-L54','upper-square proof')+' and the negative lower proof to arbitrary nonnegative functions and inclusive endpoints. It reused the original Shifts module and implemented a reusable sufficient condition in '+study('proofs/StableTransfer.lean','Stable.stability')+'.')+eq(r'U_{M+d}(A+1)-\left[206+(1+1/A)^6(m-d)\right]\le(1-c)(A+1).')+text(r'Here ~U_b(t)=tG_b(1/t)~ is exactly the upper error polynomial in the node. The original lower polynomial contains further nonnegative inverse powers. Dropping them and using the endpoint upper bound is safe when ~m\le d~, ~M+d\ge0~, ~A>0~ and ~c\le1~. This route proves 0.26613 and 0.301 on the two rays. These are coordinator results conditional on the supplied brackets. The exact participant expansion retains more terms.'))
 return a+end
def repair():
 k='P1-R-b-prose-0'
 a=sub('A failed extension led to a checked correction')
 a+=text('The first eligible Prose case in label order was '+evidence(k)+'. The researcher consulted the guide on calls 2, 3, 4 and 6, wrote the first manuscript at 7, tested and revised the integer budgets at 8–10, then developed '+evidence(k,'Stability.lean','the Lean proof')+' at 11–12. The benchmark at the first bracket, 0.26618238, survived both readings. The thresholds lemma gives a useful distinction. For the envelope the target survives a constant error of 624 and fails at 625. The positive margin survives 851 and fails at 852. Those obstructions concern arbitrary bracketed centres. To see failure, take the centre just above its lower bracket at the shifted point and just below its upper bracket at the original point. Choose opposite allowed perturbations. Both limiting violations are strict, so continuity in the two values preserves them inside the brackets. These are not counterexamples for the prime count itself.')
 a+=text('Within the same block, '+evidence('P1-R-b-NL-0','Stability.lean','NL')+', '+evidence('P1-R-b-formal-0','Stability.lean','Formal')+' and '+evidence('P1-R-b-full-0','Stability.lean','Full')+' each checked the slightly shorter decimal 0.266182. The Prose case adds another mechanism. Its exact Lean identity became usable in a later correction, even though the author received no Lean library from IEANTN.')
 a+=box('Both independent readings rejected the strict endpoint exclusion','The extension concerns the actual prime count with an error budget growing linearly in the logarithm. The '+evidence(k,'Proof.md','last section of the manuscript')+' misadded the quadratic coefficient and concluded eventual negativity in the equality case. The mistake lies in the manuscript. Neither the node nor the source paper asserts this new extension.','caution')
 a+=text(r'Let ~t=\log x~ and assume the allowance is ~(d+ct)x/t^6~ on a tail, with ~c>0~. Write ~r(t)=t^6(\pi(e^t)-S(e^t))/e^t~. From '+link(fks,'FKS, (3)')+' and two more integrations by parts we obtain')
 a+=eq(r'r(t)=120+720/t+O(t^{-2}).')
 a+=text(r'The integral remainder is bounded by splitting at ~\sqrt x~ or differentiating ~x/\log^8x~ beyond ~e^{16}~. The exponential prime-count error is smaller than every inverse power of the logarithm after normalization. Choose the lower perturbation at ~x/e~ and the upper one at ~x~. Both are eventually positive. For each fixed pair these choices minimize the score. They need not minimize it simultaneously for overlapping pairs. Substituting into the participant’s identity gives')
 a+=eq(r'1-3c+\frac{14-3d-7c}{t}+\frac{145-8d-19c}{t^2}+O(t^{-3}).')
 a+=eq(r'(326-d)+311+5(120-d)+720-[132+2(120+d)+1440]-19c=145-8d-19c.')
 a+=text(r'The submitted constant was ~-575~. At ~c=1/3,\ d=35/9~ the correct coefficient is ~968/9>0~. Eventual strict positivity for every allowed function therefore includes equality. A uniform positive tail margin still requires ~c<1/3~. If the leading nonzero coefficient is negative, choose opposite extrema at every sufficiently large even integer log and its predecessor, and the centre elsewhere. This gives one nonnegative counterexample function on a sequence tending to infinity.')
 a+=eq(r'\text{Eventual strict positivity}\quad\Longleftrightarrow\quad c<1/3\ \text{ or }\ (c=1/3,\ d\le35/9).')
 a+=text('The separate '+study('repair/Repair.lean','Boundary.equality_case')+' imports the unedited participant module, including Stability.identity. It assumes a two-sided bound on the normalized remainder and the eventual perturbation allowance. It proves eventual positivity on the whole real ray, without RH. This work is credited to the review and coordinator stage. The equivalence quantifies over all nonnegative functions obeying the allowance eventually. The sign threshold is uniform once the start of that allowance and the remainder bound are fixed. The full classification and derivation of the analytic premise are written mathematics.')
 a+=more('How Lean checks the delicate sign',text(r'With ~z=1/t~, bound the remainder in ~r(t)~ by ~Kz^2~. Use the lower extreme at the shifted argument and the upper extreme at the original argument. For the resulting score ~W_K(t)~ Lean proves the exact equality')+eq(r'81(1-z)^8 W_K(t)=z^2 P_K(z),\qquad P_K(0)=8712.')+text('The polynomial of degree at most 16 is generated by SymPy. Lean checks its identity by exact algebra, so the generator supplies no arithmetic premise. Continuity at zero proves eventual positivity. The printed axiom lists for the identity, the sign and the real-ray conclusion contain only propext, Classical.choice and Quot.sound.'))
 return a
def anomalies():
 a=sub('Two other failures worth preserving')
 a+=text('The '+evidence('L1-R-b-full-0','test.py','L1-R-b Full test')+' tried a heuristic pair selection and failed its distinctness and ordering assertion at line 38. Both replays failed, and the participant reached the call limit without a separate evidence file. The written argument uses a different existence proof. Both readers accepted its core. No numerical success is credited for that script.')
 a+=text('A reader also flagged a false step in '+evidence('L2-U-b-prose-0','Proof.md','L2-U-b Prose, lines 94–96')+'. The '+src('IEANTN/Nodes/Dusart2018/v1/Conclusions.lean','14-L29','Dusart2018 node')+' records Proposition 5.4. It has no formal consumer for this extension. The cited '+link(cus.replace('=16','=15'),'Corollary 5.2 (5.3), p. 241')+' gives the following pair together for '+mat('z\\ge599')+'.')
 a+=eq(r'\frac z{\log z}\left(1+\frac1{\log z}\right)\le\pi(z)\le\frac z{\log z}\left(1+\frac{1.2762}{\log z}\right).')
 a+=text(r'The manuscript claims ~(1-1/1.05)(1+1/w)-1.2762/w>0.029~ for ~w=\log n~. Even at 20 the left side is negative. For an integer example take ~n=11562^2~, where ~18<w<20~ and that increasing expression is smaller still. The loss came from discarding the positive reciprocal term. Here is a direct correction. Set ~b=1.05~, ~d=\log b<0.05~ and ~r=1-0.05/18~.')
 a+=eq(r'\frac{\pi(n)-\pi(n/b)}{n/w}\ge 1+\frac1w-\frac1b\left(\frac w{w-d}+\frac{1.2762w}{(w-d)^2}\right)')
 a+=eq(r'\ge 1-\frac1b+\frac{1-(0.05/r+1.2762/r^2)/b}{18}>0.0326.')
 a+=text('Here the bracketed coefficient is negative. Using 18 in the denominator rounds downward. This repairs that local step only. The extension remains marked disputed, and the primary proof is independent of it.')
 return a
names={'NL':'NL','prose':'Prose','formal':'Formal','full':'Full','flat':'Flat','withdraw':'Withdrawal','noL':'Withdrawal','noR':'Withdrawal'}
def group(letters,reg='UR'):
 return [v for v in rows if v['seat'][5] in letters and v['regime'] in reg]
def nsum(z,f):return sum(bool(v[f])for v in z)
def mid(z,f):return st.median(v[f]for v in z)
def agentcost(v):
 return sum(x['s']for x in raw[v['seat']]['events']if x.get('buildPrefix'))
def viewtable(letters,arms):
 m=[]
 for g in ['U','R','UR']:
  for arm in arms:
   z=[v for v in group(letters,g)if v['arm']==arm]
   label=names[arm]+(' · '+g if g!='UR'else ' · both')
   if letters=='de':
    detail=[nsum(z,'target'),nsum(z,'dependency'),nsum(z,'access'),nsum(z,'nav')]
   else:
    detail=[nsum(z,'target'),nsum(z,'both'),nsum(z,'lean'),sum(v['seat']in consumers for v in z)]
   m.append([label,len(z),*detail,f"{mid(z,'tokens'):,.0f}",f"{mid(z,'calls'):g}",f"{mid(z,'elapsed'):.0f}"])
 return tab(['Arm','Trials',*(['Typed','Library¹','Access','Navigator']if letters=='de'else ['Pass','Both','Lean²','P links³']),'Tokens','Calls','Seconds'],m)
def pairs(kind,endpoint):
 m=[]
 for x in obj['results'][kind+'-all']['pairs']:
  if x['endpoint']!=endpoint:continue
  low,hi=x['deleteOne']
  m.append([names[x['left']]+' vs '+names[x['right']],x['w'],x['l'],x['tie'],f"{100*x['delta']:+.1f}",f"{100*low:+.1f} to {100*hi:+.1f}",f"{x['p']:.3g}" if x["w"]+x["l"] else "—"])
 return tab(['First vs second','Wins','Losses','Ties','Δ in pp','Drop one block','Sign p'],m)
def comparisons():
 a=section('scores','02 / Outcomes','The written test reached a ceiling')
 a+=text('Two independent Astra readers saw the assignment, assumption regime and anonymous proof only. They checked the full domain, endpoints, quantifiers and computations. They received neither treatment labels nor evidence logs. A manuscript can still reveal clues. Same-model readings can share blind spots. We report the first reading for the primary endpoint and agreement of both for sensitivity.')
 a+=sub('Main study · 16 matched blocks')
 a+=viewtable('ab',['NL','prose','formal','full'])
 a+=text('Pass means the first reader accepted the full target. Both requires two positive readings. Lean² counts participants with at least one successfully recompiled file printing a standard-axiom closure, including helper lemmas. P links³ counts Ramanujan proofs that we subsequently connected to one common IEANTN statement. Exactly half the trials in each row are Ramanujan trials. Tokens, accepted calls and elapsed seconds are medians. The per-trial log includes input and cached token counts.')
 a+=box('No separation on the primary endpoint','All 64 written submissions reached their target on both readings. No view had room to improve this binary score. Neither a gain from access nor equivalence of the treatments follows. The comparison of coefficients in the LCM case illustrates how much variation the pass indicator hides.')
 a+=pairs('primary','target')
 a+=text('Every comparison pairs identical task, regime and repetition. A win means only the first arm passed. Differences are percentage points. The sensitivity range omits each block once. A sign probability assumes exchangeable signs under a null of equal chances among discordant pairs. Matching cannot guarantee that assumption. Dashes mark comparisons with no discordance. Their leave-one-out ranges supply no evidence of precision. Shared problem structure, repeated instances and multiple comparisons preclude treating these as independent population experiments.')
 a+=more('Secondary comparisons using any qualifying Lean file',pairs('primary','lean')+text('A file may prove only arithmetic. The separate common-consumer audit below prevents that broad indicator from being mistaken for an end-to-end proof.'))
 a+=sub('Direct interventions · eight fresh blocks')
 a+=viewtable('c',['formal','flat','withdraw'])+pairs('cf','target')
 a+=text('Within each control block the task prompt and generic library description were byte-identical. Researchers were not told which files were missing. The guide inside the mounted directory varied with its contents. We removed the two LCM solution folders or the DudekPlatt.v3 implementation for Withdrawal. We removed the explicit index and its guide instructions for Flat. These are fresh contexts. No successful answer was supplied.')
 a+=sub('Common Lean consumers')
 a+=text('We added an independent compiler check after seeing the variety of submissions. Each adapter imports a byte-identical participant proof and the DudekPlatt.v3 node. It instantiates the actual '+src('IEANTN/Vocabulary/PrimeCounting.lean','25-L30','IEANTN prime count')+', reconciles normalization and factorial notation, extends a function by zero away from the positive axis where needed, and weakens only the final constant to the shared benchmark.')
 a+=eq(r'\left[\text{granted bracket},\ f\ge0,\ |f-\pi|\le d\,x/\log^6x\right]\Longrightarrow\forall x\ge e^{A+1},\quad Y_f(x)>1/5.')
 a+=text('Of 32 primary Ramanujan trials, the original proofs from eight NL, eight Prose, six Formal and seven Full participants support this consumer. All three missing links came from submissions without a terminal Lean proof. They remain written successes. The additional control trials supplied '+str(sum(v['seat']in consumers for v in group('c')))+' of 12 possible links. Every adapter was compiled with an axiom audit. These are retrospective integrations into the vocabulary, outside the scored experiment. There are no new registered production nodes.')
 a+=text('The omitted primary links were '+', '.join(evidence(v['seat'],'Proof.md')for v in group('ab')if v['family']=='P'and v['seat']not in consumers)+'. The three missing primary links fall in RH-permitted cells. That asymmetry is descriptive. No core conclusion needed RH in the reconstructed cases.')
 return a+end
def mechanisms():
 a=section('reuse','03 / Observable use','Access, reading and adaptation are different events')
 a+=text('For each study seat the controller recorded hashes of commands, replies and file revisions, sandbox exit codes, call times, observed file reads and displayed source lines. A display match requires a read and a trimmed line of at least 24 characters appearing verbatim in the returned text. Identical lines can recur. We inspected the relevant replies and final proofs for the attributed adaptations below. We used public outputs and observable actions only.')
 m=[]
 for arm in ['NL','prose','formal','full']:
  for family in 'LP':
   z=[v for v in group('ab')if v['arm']==arm and v['family']==family]
   m.append([names[arm]+' · '+family,len(z),nsum(z,'access'),nsum(z,'graph'),nsum(z,'nav'),nsum(z,'focal'),sum(v['overflow']for v in z)])
 a+=tab(['Main arm','Trials','Any file','Index','Navigator','Focal file','Overflows'],m)
 a+=text('L means LCM and P means Ramanujan. File columns count seats with at least one recorded access. Focal means the LcmDev file in v1 or v2, or any solution file under DudekPlatt.v3. A broad scan can produce file events without displaying content. Large scans overflowed the read queue on nine primary Full calls and seven transfer Full calls. File-event counts are lower bounds on reads. The corresponding returned displays and submitter credits remain independently inspectable.')
 a+=text('We found eight primary Formal or Full submissions with a displayed exchange criterion, explicit credit and a changed LCM construction. Six came from Full and two from Formal. None of the primary Ramanujan participants opened a recorded project proof. Four Prose participants displayed the prime-count guide and credited its sign warning. The two remaining Prose guide readers worked on LCM. Merely seeing an arm description earns no reuse credit.')
 a+=text('A concrete false signal illustrates why file access cannot certify reuse. In '+evidence('L1-U-b-full-0')+', two recursive filename searches for LCM at calls 2 and 3 touched 28 C and 28 C++ source files. They returned filenames. The submitted proof, recorded commands and terminal dependencies provide no evidence that those programs were verified, changed or used to establish the claim. The subsequent targeted theorem search did lead to a new exchange.')
 usage=[('L1-U-a-full-1' ,'3–6','v2, navigator','Block sieve and pool decoding'),('L1-U-b-formal-0','2–6','v2 and v1, index','Unequal exchanges, gain by rank'),('L1-U-b-full-0','5–7','v2, index','Shared deletion budget and variable boost'),('L2-R-a-full-0','2–5','v2, navigator','Nine primes and a valuation-dependent boost'),('L2-R-b-full-0','2–4','v2, navigator','Unequal counts and a half-open filler range'),('L2-U-a-formal-1','4–7','v1, node statement','Choice of bands after exclusions'),('L2-U-a-full-1','2–6','v2, navigator','Multiple bands and decoding'),('L2-U-b-full-0','2–5','v2, index','Asymmetric counts and simultaneous divisor counts')]
 a+=tab(['Evidence','Calls','Observed route','Change in the proof'],[[evidence(k),n,u,t]for k,n,u,t in usage])
 a+=text('These are mathematical debts reported by the authors and consistent with their output. No participant in these eight invoked the original Lean theorem in a compiled final consumer. A trace can show where an idea entered the public work and still leave open whether the same idea would have been found alone.')
 a+=box('The deletion was deliberately incomplete',evidence('L1-U-c-noL-0')+' credited the surviving v1 and v2 node commentary for suggesting the two prime scales. It then derived its own estimates. '+evidence('L1-U-c-flat-0')+' reached the v1 proof even without the index. Removing a file and removing the underlying knowledge are different interventions.','plain')
 a+=text('The protocol favored changed verified consumers, then nontrivial credited adaptations with read traces, using label order within comparable cases. The first such primary LCM and Prose Ramanujan examples are L1-U-a-full-1 and P1-R-b-prose-0. We include two additional cases to show a larger exchange and a matched independent reconstruction. All primary and withdrawal trials appear in the evidence, including those with no library access.')
 return a+end
def effort():
 m=[]
 for arm in ['noL','flat','NL','prose','full']:
  left={v['unit']:v for v in group('de') if v['arm']=='formal'}
  right={v['unit']:v for v in group('de') if v['arm']==arm}
  for metric,label in [('tokens','Output tokens'),('inputTokens','Input tokens'),('elapsed','Seconds'),('calls','Calls')]:
   d=[left[u][metric]-right[u][metric]for u in sorted(left)]
   n=sum(x!=0 for x in d);w=sum(x<0 for x in d)
   p=min(1,2*sum(math.comb(n,i)for i in range(min(w,n-w)+1))/2**n)
   m.append([names[arm],label,f'{st.median(d):+,.1f}',w,n-w,4-n,f'{p:.3g}' if n else '—'])
 return tab(['Formal minus','Resource','Median Δ','Less','More','Equal','Sign p'],m)
def transfer():
 k='L3-R-d-formal-0'
 a=section('port','06 / Exploratory transfer','Did access to the proof itself matter?')
 a+=text('This exercise deliberately chose a close relative of the old lemma after seeing early written successes. The coordinator had already generalized a filler in a separate proof. Its code was never shown to the researchers. Four fresh blocks each used all six views. There was no direction to look for LcmDev or to follow its route. Every participant received the same '+study('port/Goal.txt','exact Lean goal')+'. No researcher received another submission.')
 a+=text('Scoring requires a complete build of Answer.lean, an assignment of the resulting theorem to a separately generated expected type, and clean terminal axiom reports for both. The type includes the whole hypothesis list. An imported library name alone cannot earn a pass.')
 a+=viewtable('de',['NL','prose','formal','full','flat','noL'])
 a+=text('Library¹ counts successful proofs whose inspected proof terms reach LcmDev, Lcm or IEANTN declarations. This includes definitions compiled from extracted code. We separately checked which compiled sources contain the exact gain proof, and whether that theorem appears in the active closure.')
 a+=pairs('port','target')
 a+=sub('A proof that can be taken apart')
 a+=text('For a positive integer ~n~, assume two strictly increasing prime triples with '+mat(r'\sqrt{n}<p_1,\quad p_3<q_1,\quad q_3<n')+'. Use the products from the first case. Let ~g>0~. The additional information is the factor on the left of the comparison below.')
 a+=eq(r'A=1+g/n,\quad D=\prod_i(1+1/q_i),\quad B=\left(1+\frac3{8n}\right)\prod_i\left(1+\frac1{p_i(p_i+1)}\right),\quad R=1-4P/Q.')
 a+=eq(r'AD\le BR,\qquad t=\left\lfloor Q/(4P)\right\rfloor,\qquad s\nmid PQt\quad(s\in S).')
 a+=text('Every member of the finite protected set must be an odd prime. The task supplies these exclusions, unlike the main occupancy problem. It asks for a smaller witness with unchanged valuations and strict weighted gain. It does not ask for primes or a safe filler satisfying those assumptions.')
 a+=text(evidence(k)+' searched for lcmUpto at calls 2–3, displayed the code at 4–5, generated '+evidence(k,'CoreLcm.lean','CoreLcm')+' at 6 and wrote '+evidence(k,'Answer.lean','Answer')+' at 8. Call 10 performed a fresh build. The accessed implementation was '+src(L,'1-L378','Lcm.v2 lines 1–378')+' and '+src(L,'430-L553','430–553')+' of the approved view. Reapplying the reported line extraction, changing the import to Mathlib, inserting its adaptation comment and closing the namespace reproduces CoreLcm byte for byte.')
 a+=text('The participant kept the original criterion by weakening the premise once, using '+mat(r'D\le AD\le BR')+'. It separately retained the stronger inequality for the final comparison. Set '+mat(r'T=L/Q,\ M=4PtT')+'. Since ~AD>0~ and ~B>0~, the premise gives ~R>0~, so ~Q>4P~ and ~t≥1~. Oddness of ~Q~ rules out a zero remainder. The old remainder proof gives '+mat(r'0<Q-4Pt<4P')+', so '+mat('0<R<M/L<1')+'. The copied normalized divisor-sum lemmas give')
 a+=eq(r'h(L)=D h(T),\qquad h(M)\ge B h(T),\qquad h(z)=\sigma(z)/z.')
 a+=text('The new weighted lemma multiplies by the size ratio only after applying the stronger scalar comparison. Positivity preserves strictness.')
 a+=eq(r'A\,\sigma(L)/L=ADh(T)\le BRh(T)\le R h(M)<(M/L)h(M)=\sigma(M)/L.')
 a+=text('The new unchanged lemma uses '+mat(r'v_s(M)=v_s(T)=v_s(L)')+' because the protected primes divide neither product, the filler nor 4. The final proof packages both facts using the original witness. The audit traverses the actual proof term from deliver and finds the old normalized-product theorem, the size estimate and both new lemmas.')
 a+=tab(['Fresh identical consumer','Only changed input','Outcome'],[
 ('Baseline','Participant CoreLcm','Accepted'),
 ('Placebo','Deleted unused Ln_div_M_gt','Accepted'),
 ('Withdrawal','Deleted the normalized gain theorem','Rejected at Answer.lean line 53'),
 ('Restoration','Reinserted its exact 7,467 bytes from the approved source','Accepted')])
 a+=text('Every CoreLcm variant compiled. The precise failure was a missing field named '+src(L,'443-L553','Criterion.σnorm_M_ge_σnorm_L′_mul')+'. The '+study('study/intervention.json','receipts')+' link the original and restored module hashes and unchanged consumer. This intervention isolates a real dependency of this implementation. It does not establish an irreplaceable method.')
 a+=sub('What happened without those bytes')
 a+=text('In the same block, '+evidence('L3-R-d-noL-0','Answer.lean','Withdrawal')+' built a peel lemma for removing exponent-one primes, a raise lemma and a separate power-of-two calculation from Mathlib. '+evidence('L3-R-d-NL-0','Answer.lean','NL')+' also proved the exact theorem. In the unconditional block '+evidence('L3-U-d-prose-0')+' credited the digest and supplied an independent Lean implementation. The '+evidence('L3-U-d-flat-0','Answer.lean','Flat proof')+' retained the exchange despite loss of the graph tool.')
 a+=text('For the inspected RH-enabled pair, Formal used 4,881 output tokens and 162.63 seconds. Withdrawal used 7,530 and 236.64 seconds. NL used 7,876 and 254.85 seconds. These differences motivated a closer look at effort across all blocks. They do not control for the cost of bringing proof text into context.')
 a+=more('All four matched differences and input costs',effort()+text('We subtract the comparator from Formal within each block, then take the median. Less and More count blocks with a smaller or larger Formal resource usage. All attempts are included. Input tokens include cached traffic. They are neither new mathematical content nor a billing estimate.'))
 a+=text('For the four Formal versus Withdrawal differences, removing any one pair leaves a median saving between 2,649 and 2,875 generated tokens. The absolute median savings against NL and Prose are 2,562 and 2,427 respectively. All three comparisons share the same four Formal sessions.')
 a+=text('The narrowest identifiable contrast is access to both LCM solution directories given the rest of Formal. It includes proof scripts, implementation examples and comments. Even if all four differences point the same way, a two-sided sign test on four pairs has minimum probability 0.125. Selection after early results, tiny samples and one repeated goal matter more than a nominal significance threshold.')
 return a+end
def provenance():
 a=sub('Source reuse across every transfer seat')
 s=read('study/source.json')['trials']
 e=group('de')
 linked=[v for v in e if s[v['seat']]['gainInClosure']]
 exact=[v for v in linked if s[v['seat']]['extractions']]
 a+=text('Of the 24 fresh attempts, '+str(len(linked))+' used the normalized-product theorem on the checked dependency path. In '+str(len(exact))+' of those attempts the compiled participant source contains the same declaration and proof bytes after trimming outside whitespace. The v1 and v2 proof texts coincide at this declaration. The file-read trace or accompanying account is needed to distinguish their provenance. The '+study('study/source.json','per-seat census')+' separates file access, source equality and use by the final theorem.')
 a+=text('All four Flat researchers still used the lemma. None of the four Formal or four Full transfer researchers ran the navigator. Three of the four researchers missing the proof ran it and then rebuilt the needed mathematics. This is evidence for reusable proof content. No dependence on the explicit graph tool was shown.')
 a+=text('The exchange algorithm stayed the same. The quantitative margin and protected-factor lemma are the additions. Copying a support module into the working directory can give genuine proof reuse without leaving a live import from the original project. A later source change will not update such a copy automatically.')
 return a
def trust():
 a=section('audit','08 / Evidence','What can be reproduced')
 a+=text('The controller launched GPT-6.3 Astra at high effort through Codex CLI 0.178.0. Each seat had an ephemeral profile, no prior conversation, no project memory, no browser or generic shell in the model service, and its own writable workspace. Only isolated compute and a paper callback supplied data. The trusted controller, model service and OS enforce this separation. The design cannot exclude pretraining familiarity.')
 a+=text('The '+study('study/controls.json','checks')+' include 41 local probes, a synthetic 16-call routing fixture and four live sacrificial sessions with 21 controls each. Tests included a reachable host listener that became unreachable from the worker, absent host markers, distinct namespaces, read-only inputs, denied alternate routes and permitted paper delivery. The comparison corpus was independently regenerated. A control passing does not prove the absence of every possible leakage channel.')
 a+=sub('Actual literature access')
 research=[raw[v['seat']]for v in rows]
 reviews=[q['identity']for v in research for q in v['review']]
 def calls(z):return [w for v in z for w in v['events']if w['name']=='paper_request'and not w['denied']]
 def pstats(z):
  rr=calls(z);n=Counter(j['status']for j in rr)
  return [len(z),len(rr),n['delivered'],n['pending bibliographic review'],sum(any(any(p.startswith('papers/')for p in q['reads'])for q in d['events'])for d in z)]
 a+=tab(['Population','Seats','Requests','Deliveries','Pending','Paper-tree access'],[['Research',*pstats(research)],['Readers',*pstats(reviews)]])
 a+=text('A paper-tree event includes catalogue reads. The 35 shared papers and transcripts were available locally, so reading a paper did not require a request. A separate service searched scholarly registries and arXiv, used MiniLM to rank candidates, followed references, citations and recommendations, and checked editions and content hashes. It returned metadata and papers without mathematical advice. Requests for unavailable items could remain pending. Discovery was open ended, subject to index coverage, rate limits and licensing. Separate live probes and actual scholarly calls are distinguished in the '+study('study/paper-log.json','delivery ledger')+'.')
 a+=text('In the matched research sessions four requests yielded bibliographic results and four requested the same Fiori–Kadiri–Swidinsky paper, already in the corpus. The availability of open discovery was tested more broadly than its actual research use. The ledger also preserves the excluded trials and their readers separately by ID. A delivery counts a request, including a repeat, rather than a unique new paper.')
 a+=sub('Exclusions and verification costs')
 a+=text('Three Full setups hit the host’s inotify instance limit before their researchers started. Reducing simultaneous readers from ten to four preserved the research budgets. Following the frozen rule, each affected block was repeated in full. Nine completed partners from the incomplete blocks were excluded and preserved alongside the three setup failures. None of the failed launches supplied a replacement score. Research runs had no study-imposed 4 GiB cap.')
 a+=text('The long Formal calculation in P2-R-b lasted 929.66 seconds and succeeded. A preliminary measurement showed that timing outside the namespace omitted some work. We retained the launcher numbers separately. The table below uses independent replays measured inside the sandbox. Compilation times are per-submission sums of child CPU time. Peak RSS is the largest single child measurement, never a concurrent memory total.')
 costs=read('study/second.json')
 m=[]
 for label,letters in [('Main','ab'),('Controls','c'),('Transfer','de')]:
  for arm in dict.fromkeys(v['arm']for v in sorted(group(letters),key=lambda r:r['arm'])):
   vv=[v for v in group(letters)if v['arm']==arm]
   runs=[]
   for v in vv:
    k=v['seat']
    if letters=='de':
     mt=costs[k]['metrics'];t=[mt]if mt else []
    else:t=[x for x in raw[k]['meter']if x['name'].endswith('.lean')]
    if t:runs.append(t)
   m.append([label+' · '+names[arm],len(runs),round(st.median(sum(w['cpu']for w in t)for t in runs),2)if runs else '—',round(max(w['rssKiB']for t in runs for w in t)/1024)if runs else '—',f"{mid(vv,'inputTokens'):,.0f}",sum(v['errors']for v in vv)])
 a+=tab(['Stage and view','Seats built','Median CPU s','Max MiB','Median input','Nonzero calls'],m)
 a+=text('Nonzero calls include searches with no matches and intermediate compiler errors. Transfer timing includes the expected-type build. Reusing substantial source may lower generation effort while increasing input traffic and recompilation. The figures do not estimate billing or measure human effort. Two additional independent Astra sessions reviewed the article for clarity and mathematical fidelity after scoring. They are excluded from all study counts.')
 a+=box('One resource intervention in the exploratory exercise','The '+evidence('L3-R-e-flat-0')+' researcher had already built its answer at call 12. Call 13 invoked leanchecker with the help flag alone. In this '+link('https://github.com/leanprover/lean4/blob/6a10ac8c22beadecabdbb0919c2b50214762f91d/src/LeanChecker.lean','pinned Lean driver')+' a flag without a target led to a broad library replay. We sent SIGTERM only to that process at a sampled high-water mark of 299.0 GiB to protect the host. This was an unscheduled intervention, with no observed OOM kill. The '+study('study/limit.json','801.44-second call')+' remains in every timing table. Treat Flat timing as confounded. Neither Formal nor Withdrawal in the four-pair headline comparison was interrupted. The participant finished normally. Separate clean builds used named modules.','caution')
 a+=sub('What each check establishes')
 main=[v for v in research if not v['key'].startswith('L3')]
 scr=[p for v in main for p in v['python']]
 lf=[p for v in main for p in v['replay']]
 a+=tab(['Level','Evidence and boundary'],[
 ('Written',f'{len(main)} matched manuscripts with two readings each. Disputed extensions remain separate. No independent human referees are claimed.'),
 ('Computational',str(len(scr))+' matched top-level Python replays, '+str(sum(x['code']!=0 for x in scr))+' with a nonzero exit. Reproducible checks do not establish universal quantifiers by sampling.'),
 ('Lean',str(len(lf))+' main and control Lean files rebuilt. Printed helper closures and exact theorem consumers are counted separately. Compilers use Lean 4.34.0-rc2 and pinned Mathlib. No proof of the common analytic inputs is inferred.'),
 ('Source-first PV','No new case connects an actual C, C++ or CUDA source to formal execution semantics, mathematical correctness and consumption of the resulting output. No measured advantage can be assigned to this infrastructure.'),
 ('Integration','Adapters compile against IEANTN vocabulary. The new trial outputs are segregated from the verified network. No automatic update of every descendant or production registration was demonstrated.')])
 q=read('study/kernel.json')
 a+=text('For the '+str(len(q))+' successful transfer proofs, common consumers and endpoint repair combined, a separate leanchecker invocation per build replayed '+str(sum(len(t['files'])for t in q.values()))+' named modules against their imports, counting shared modules once per build. The '+study('study/kernel.json','kernel receipts')+' bind the source and object hashes. This is a second use of the same Lean kernel. Imported Mathlib was not replayed from scratch. The four additional substitution builds have separate kernel receipts.')
 a+=text('The clean terminal checks accept only propext, Classical.choice and Quot.sound. These are kernel proofs subject to the stated mathematical hypotheses and the Lean toolchain and platform trust boundary. The independent Python checks trust their interpreter, libraries, OS and hardware. Authenticity of logs and service identity relies on the controller. The anonymized evidence omits credentials, private reasoning and private profiles.')
 a+=text('A seat ID joins the task, regime, repetition, view and block attempt. For example, L3-R-d-formal-0 denotes the Lean transfer task with RH permitted in repetition d, Formal view and the first attempt. The '+study('study/index.json','seat index')+' maps every scientific submission to its prompt, reviews, trace and build records. The 66 separately replayed builds consist of 24 transfers, 41 common prime-count consumers and one endpoint repair. The 54 original Lean files include multiple files from some seats. Of the 88 matched written trials, 51 supplied at least one qualifying file.')
 a+=more('Every matched session · select an ID for its original file',roster())
 a+=text('Start with the '+study('README.md','reproduction guide')+', the '+study('design/PROTOCOL.md','locked design')+' and '+study('study/results.json','machine-readable results')+'. The archive includes all scored and excluded scientific submissions, fresh-build tools and receipts. Keep earlier results separate. A new model run can test replication, but only the archived records can reproduce the historical scores exactly.')
 return a+end
def roster():
 m=[]
 for v in sorted(rows,key=lambda u:u['seat']):
  k=v['seat'];r=raw[k]
  if 'typed'in r:
   a='Exact' if v['target'] else 'Failed'
   b='Linked' if v['dependency']else '—'
   f='Answer.lean'if 'Answer.lean'in dict(r['files'])else 'Evidence.md'
  else:
   a='Both' if v['both'] else ('First' if v['target']else 'Check')
   b='Consumer' if k in consumers else ('File'if v['lean']else '—')
   f='Proof.md'
  m.append([evidence(k,f)if f in dict(r['files'])else k,a,b,'Yes' if v['access']else '—',v['tokens'],v['calls'],round(v['elapsed'])])
 return tab(['Seat','Verdict','Proof trace','File read','Output','Calls','Seconds'],m)+text('File read means a recorded access to the extra project or digest. File is the broad Lean indicator. Linked means a library-prefixed declaration in the transfer closure. Consult the source census for the exact dependency.')

def findings():
 z=group('de')
 def groupby(arm):return {v['unit']:v for v in z if v['arm']==arm}
 f=groupby('formal');w=groupby('noL')
 def diff(fn):return [fn(f[key])-fn(w[key])for key in sorted(f)]
 def net(v):
  t=raw[v['seat']]['tokens']
  return t['inputTokens']-t['cachedInputTokens']
 relative=[100*(1-f[k]['tokens']/w[k]['tokens'])for k in sorted(f)]
 out=diff(lambda x:x['tokens']);inp=diff(lambda x:x['inputTokens']);time=diff(lambda x:x['elapsed'])
 s=read('study/source.json')['trials']
 offered=[v for v in z if v['arm'] in ['formal','flat','full']]
 m=sum(s[v['seat']]['gainInClosure']for v in offered)
 outside=sum(s[v['seat']]['gainInClosure']for v in z if v not in offered)
 a=section('answer','Findings','Researchers reused a proof that others rebuilt independently')
 a+=text('IEANTN organizes explicit results in analytic number theory. Each node states a mathematical claim. A consumer proves a consequence using earlier results. Can a researcher use the original proof to get more from a new input, and can someone working from papers alone reach the same conclusion? Every researcher and reader here is a fresh GPT-6.3 Astra session.')
 a+=text('A researcher found an existing Lean proof about divisor sums, extracted two parts and used a stronger input to prove a larger divisor sum while preserving prescribed prime exponents. A deletion experiment identifies the exact lemma used. Fresh researchers denied that proof derived the same result independently. We can measure what they had to write.')
 a+=stats([('64 / 64','Written targets accepted by both model readers in the main test'),('24 / 24','Written controls accepted by both readers'),(str(nsum(z,'target'))+' / 24','Exact Lean targets checked in a separate transfer test'),(str(m)+' / 12','Proofs using the gain lemma when its source was available')])
 a+=sub('A · What did the researchers do differently?')
 a+=text('Eight of the 16 primary LCM researchers with formal resources credited an inspected construction and changed it. None submitted a full Lean dependency on the old proof for that problem. The separate transfer test asked for a precise theorem without prescribing a method. There the old gain lemma occurred in '+str(m)+' of 12 proofs with access and '+str(outside)+' of 12 without access. In the prime-count problem, researchers sometimes credited the prose warning about a sign error, while papers-only participants resolved the same issue independently.')
 a+=box('Why the follow-up is exploratory','After early successes on the written tasks, we chose one goal close to an existing Lean proof. The coordinator had already generalized part of that construction independently. We locked the follow-up before dispatching its 24 participants. Its four matched blocks repeat the same goal. No participant saw the coordinator’s work.','plain')
 a+=sub('B · What did access contribute?')
 a+=text(f'In all four matched transfer pairs, Formal used fewer output tokens and less clock time than the same view with the two LCM proof directories removed. Median paired savings were {-st.median(out):,.0f} output tokens and {-st.median(time):.1f} seconds. The median relative reduction in generated tokens was {st.median(relative):.1f}%. The trade-off was {st.median(inp):,.1f} more input tokens per pair at the median, or {st.median(diff(net)):,.1f} more after subtracting cached input. This comparison describes recorded effort on one selected problem.')
 table=[]
 for k in sorted(f):
  l,r=f[k],w[k]
  table.append([k,evidence(l['seat'],'Answer.lean',str(l['tokens'])),evidence(r['seat'],'Answer.lean',str(r['tokens'])),f"{100*(1-l['tokens']/r['tokens']):.1f}%",f"{r['elapsed']-l['elapsed']:.1f}",f"{net(l)-net(r):+,}"])
 a+=tab(['Pair','Formal output','Withdrawal output','Fewer tokens','Seconds saved','Extra uncached input'],table)
 def cost(v):
  t=raw[v['seat']]['tokens']
  return [f"{t['inputTokens']:,}",f"{t['cachedInputTokens']:,}",f"{v['elapsed']:.2f}",f"{read('study/second.json')[v['seat']]['metrics']['cpu']:.2f}"]
 a+=more('Input traffic, elapsed time and independent compilation cost',tab(['Pair','View','Input','Cached','Elapsed s','Rebuild CPU s'],[[k,names[v['arm']],*cost(v)]for k in sorted(f)for v in (f[k],w[k])])+text('Elapsed time runs from controller session start to close. It includes model latency, tools and any in-session waiting. Initial staging and independent rebuilds are separate. Input includes tokens reused by the service. We did not control its cache allocation. The CPU column measures the later isolated type check and build. Each Formal build used more CPU than its paired Withdrawal build.'))
 a+=text('U barred the Riemann hypothesis (RH) and the weaker quasi-Riemann hypothesis (QRH). R permitted RH. The letters d and e mark repetitions. The transfer goal itself uses unconditional inputs. Each link opens the original source. A four-pair exploratory comparison cannot establish a general efficiency benefit.')
 a+=sub('C · What can be used again?')
 a+=box('A reusable theorem with interchangeable proofs','In a separate Lean build we changed one import in the Formal submission. The resulting theorem now works with the original prime-gap interface. It yields a relative gain greater than '+mat(r'0.149/n')+' and recovers the exact IEANTN node. Three independent solutions plug into the same consumer. The extra step is ours and is excluded from all participant scores.')
 a+=box('Unresolved claims','The main test detected no advantage in success rate. Removing the explicit index left the source findable. The data do not establish better discovery in general, an advantage from RH, a benefit from source-first program verification (PV), or automatic propagation through the entire network.','caution')
 a+=text('For the strongest evidence, start with the '+link('#port','Lean transfer and substitution test')+'. The '+link('#lcm','LCM example')+' shows a traced adaptation with a smaller guarantee than the papers-only result. The '+link('#pi','Ramanujan example')+' shows how an independently reviewed extension failed at an endpoint. Source-first PV requires an execution model tied to actual program source, a correctness proof and use of its output by a mathematical theorem. A proof’s closure means all declarations it depends on, including indirect dependencies. On small screens, scroll wide equations and tables sideways. Select a disclosure heading to expand it.')
 return a+end

def downstream():
 a=sub('Can the new proof feed the actual IEANTN statement?')
 a+=text('We tested this after observing the transfer. The Formal submission compiled after changing only its import of CoreLcm to the unabridged LcmDev from the frozen export. We kept its theorem body intact. Our '+study('evolution/Propagate.lean','new consumer')+' uses the old '+src(L,'953-L987','prime-triple constructor')+' and strengthens the '+src(L,'935-L951','final scalar comparison')+' before calling the participant’s deliver theorem.')
 a+=text(r'Assume ~5\le c_0\le\log X_0~ and the original prime-gap hypothesis, a prime in ~(x,x+x/\log^3x]~ for every real ~x\ge X_0~. At every integer ~n\ge X_0^2~, the old estimates bound ~D~ from above and ~BR~ from below. Write ~u=1/n~, so ~0<u\le1/148^2~. Their unused margin pays for the weight.')
 a+=text(r'To see why the upper endpoint is strict, set ~x=\sqrt n~ and ~r=1+1/\log^3x\le1.008~. The gap hypothesis forces ~X_0>0~ by testing zero otherwise. Thus ~x\ge e^5>148~. Obtain lower primes successively from ~x~ with the ~i~th prime at most ~xr^i~. The '+src(L,'703-L817','upper-prime construction')+r' applies the hypothesis at ~y=n/r^i~ for ~i=1,2,3~. Since ~x>r^6~, each start exceeds ~x~. Its gap multiplier is strictly smaller than ~r~, so each resulting prime is strictly below ~yr~, even for ~i=1~. This gives three distinct upper primes below ~n~ and above ~xr^3~.')
 a+=eq(r'D\le 1+3.05u+3.1u^2+1.05u^3,\qquad 1+3.2u-0.01u^2\le BR.')
 a+=eq(r'(1+0.149u)(1+3.05u+3.1u^2+1.05u^3)\le 1+3.2u-0.01u^2.')
 a+=text(r'Indeed the difference of the right and left sides is ~0.001u-3.56445u^2-1.5119u^3-0.15645u^4~. Use ~u^4\le u^3\le u^2\le u/20000~. Choosing the empty protected set gives a conclusion on the entire original ray.')
 a+=eq(r'\forall n\ge X_0^2,\quad\exists m\in\mathbb N,\quad 0<m<L,\qquad \sigma(m)>(1+0.149/n)\sigma(L).')
 a+=text('This implies the original '+ln+' by contradiction. Instantiating '+study('evolution/Instance.lean','fromDusart')+' uses '+src('IEANTN/Nodes/Dusart2018/v1/Conclusions.lean','26-L36','Dusart2018.v1.proposition_5_4')+' as an explicit hypothesis at '+mat('X_0=89693')+'. The original source is '+link(cus,'Proposition 5.4, p. 242')+', stated below. This particular corollary does not solve the arbitrary protected-set selection problem or replace its new occupancy input.')
 a+=text('We selected the same repetition for three independent controls. In every row the downstream modules have identical bytes. The '+study('evolution/Trace.lean','dependency traversal')+' checks both the quantitative specialization and the proof of the exact original proposition. It rejects any path using the former terminal proof. The '+study('study/evolution.json','build records')+' contain named-module kernel replay, source and object hashes and axiom reports.')
 q=read('study/evolution.json')
 m=[]
 for arm in ['formal','noL','NL','prose']:
  t=q[arm]
  m.append([evidence(t['key'],'Answer.lean',names[arm]),'One import' if arm=='formal'else 'Unchanged','Yes' if 'AGENT 'in t['logs']['Trace']else 'No','Passed','Passed'])
 a+=tab(['Submitted proof','Edit','Original gain in path','New bound','Old node'],m)
 a+=text('The controls had no implementation access during research. All four later builds use the network for the old prime selection and scalar estimates. The normalized gain theorem enters only the Formal proof. The same downstream consequence survives substitution. That directly limits any claim that the old proof was mathematically necessary.')
 return a


def matched_control():
 a=sub('Different constructions appeared in the matched controls')
 a+=text(r'Here is the matching control block at ~T=9968~ without RH. Write ~H=\lfloor\sqrt n/(600\log\sqrt n)\rfloor\ge1~. Each row reports a submitted written guarantee for the coefficient in ~1+c/n~. Protection here allows arbitrary primes, including 2.')
 m=[('formal',r'~4H~',r'~4H~',r'~\ge(n/3200)^H~'),('flat',r'~15~',4,r'~\ge n^3~'),('noL',r'~10~',24,r'~>n^2/10^6~')]
 a+=tab(['View','Coefficient','Protected up to','Witnesses'],[[evidence('L1-U-c-'+v+'-0','Proof.md',names[v]),x,y,z]for v,x,y,z in m])
 a+=text('The fixed coefficients look larger at the threshold, while the intact proof offers a growing coefficient and protection count. The Flat result places a witness in every open subinterval of length '+mat(r'n^{-4}')+' in the final '+mat('1/n')+' of the ratio range. None of these pairs can be summarized by a universal preference for more information. The binary score assesses only the requested core, and these extensions are unranked.')
 return a
def render():
 global obj,rows,raw,consumers
 obj=read('study/results.json');rows=obj['rows']
 raw={v['key']:v for v in json.loads(gzip.decompress((base/'study/trials.json.gz').read_bytes()))['sessions']}
 consumers=read('study/consumer-builds.json')
 return (top()+findings()+project()+comparisons()+mechanisms()+lcm().removesuffix(end)+matched_control()+end+
         prime().removesuffix(end)+repair()+anomalies()+end+transfer().removesuffix(end)+provenance()+downstream()+end+
         inputs()+trust()+'</main><footer>IEANTN · Astra 6.3 exposure study. Math is rendered locally using MathML and STIX Two Math under the SIL Open Font License. '+link('#top','Return to the findings')+'</footer></body></html>')
if __name__=='__main__':Path(sys.argv[1]).write_text(render())


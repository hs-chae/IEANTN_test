"""Build one offline report from the signed-off comparison files. No remote assets."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
from cases import chapters,density,entropy
import html,base64
from latex2mathml.converter import convert
from functools import lru_cache
from html import escape as esc
font=base64.b64encode((base/'repro/STIXTwoMath-Regular.ttf').read_bytes()).decode()
ofl=(base/'repro/OFL.txt').read_text().replace('--','—')
repo='https://github.com/hs-chae/IEANTN_test'
root=repo+'/blob/exposure_test/EXPOSURE_BUILD_RECEIPTS/supplement/pushed1/'
pin=(base/'control/pin').read_text().strip()
cfg=load(base/'freeze.json')
def link(h,t):return '<a href="'+esc(h,quote=True)+'">'+t+'</a>'
def sf(f,t):return link(root+f,t)
def code(v):return '<code>'+esc(str(v))+'</code>'
def num(x):return f'{x:,}'
@lru_cache(None)
def mathml(s):
 if any(q in s for q in ('\\href','\\url','\\class','\\style','\\html','\\unicode','\\include','\\color','\\input')):raise ValueError(s)
 x=convert(s,display='inline').replace('<mi>&#x0007E;</mi>','<mo>∼</mo>')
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
def th(x):
 if not x:return '—'
 if x=='x>alpha':return mathml(r'x>\alpha')
 return mathml(x.replace('>=',r'\ge ').replace('e*',r'e\cdot '))
def captext(v):
 if not v:return '—'
 if type(v)==int:return num(v) if v<10**18 else mathml(str(v))
 if v.startswith(('choose(','central','exp30000','mixed','exp110000')):
  import counts
  return mathml(counts.latex(v))
 if v.isdigit() and len(v)>45:
  n=int(v)
  if not n&(n-1):return mathml('2^{'+str(n.bit_length()-1)+'}')
  if n**5<=10**18891<(n+1)**5:return mathml(r'\lfloor 10^{18891/5}\rfloor')
  return mathml(v[0]+'.'+v[1:9]+r'\ldots\times10^{'+str(len(v)-1)+'}')
 return mathml((r'{<}\,' if v.startswith('open:')else '')+v.removeprefix('open:'))
def ref(k):
 return link('#'+k,k.split('-')[0]+' '+k.split('-')[1].replace('full','Full'))
def label(k):return k.split('-')[0]+' '+k.split('-')[1].replace('full','Full')
arms=['NL','full']
names={'U':'U · Unconditional','W':'W · Weak zero strip','R':'R · Full RH'}
def header():
 style=(base/'repro/style.css').read_text()
 nav=[('verdict','Result'),('design','Design'),('score','Comparisons'),('lcm','Finite gains'),('entropy','Multiplicity'),('root','Last zero'),('density','Density'),('pi','Unit jump'),('medium','Earlier tail'),('ledger','All 36'),('trace','Use'),('audit','Audit'),('next','Phase 2')]
 return '<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="Content-Security-Policy" content="default-src \'none\'; font-src data:; style-src \'unsafe-inline\'"><title>Did full IEANTN improve the mathematics? · Phase 1</title><style>'+style.replace('FONTDATA',font)+'</style><!-- '+ofl+' --></head><body id="top"><header><div class="shell"><div class="kicker">IEANTN &nbsp; / &nbsp; Pushed exposure &nbsp; / &nbsp; Phase 1 &nbsp; / &nbsp; 17 December 2026</div><h1>Did full access to IEANTN improve the mathematics?</h1><p>Strong LCM and Strong Ramanujan &nbsp; · &nbsp; GPT-6.3 Astra &nbsp; · &nbsp; Six matched pairs per regime</p></div></header><nav aria-label="Sections"><div class="shell">'+''.join(link('#'+a,b)for a,b in nav)+'</div></nav><main class="shell">'
def design():
 a=section('design','01 · What was compared','Two instructions, one mathematical task')
 a+=para('The unit of comparison is one pair of fresh researchers. Both could use local science tools and the same academic gateway. The treatment combined the approved network with instructions to exploit it. The control received equally direct encouragement to pursue papers and develop independent computations. This comparison cannot separate the wording from access.')
 a+=table(['Regime','Granted about every nontrivial zeta zero '+r'~\rho~','Pairs'],[
 ('U','No global strip assumption. Unconditional finite verification allowed.',6),('W',r'~\Re\rho\le11/12~ and symmetry. The stronger ~7/8~ strip was not granted.',6),('R',r'~\Re\rho=1/2~ with multiplicities. No GRH or spacing assumptions.',6)])
 a+=para('All participants tackled both problems. Let '+r'~L_n=\operatorname{lcm}(1,\ldots,n)~ and let ~\sigma~ sum positive divisors. A constant triple ~(N,c,r)~ requires at least ~r~ distinct positive integers ~m<L_n~ at <em>every</em> integer ~n\ge N~ satisfying')
 a+=eq(r'n\left(\frac{\sigma(m)}{\sigma(L_n)}-1\right)>c>0.')
 a+=para('The second problem uses inclusive prime counts on real arguments. Set '+r'~t=\log x~ and define')
 a+=eq(r'G(x)=\frac{ex}{t}\pi(x/e)-\pi(x)^2,\qquad Y(x)=\frac{t^6}{x^2}G(x)\qquad(x>1).')
 a+=para(r'The target is strict positivity on a whole real ray, with separate comparisons of the strongest explicit lower functions. We also track the onset of ~Y>1~ and the stated coefficients in ~Y>1+a/t~. An earlier start need not give a better lower bound everywhere.')
 a+='<h3>A common input with a proof</h3>'
 a+=para('Both arms received '+sf('design/input/windows.csv','252 new prime-window rows')+r' with matching C++ and Python computations. For each supplied ~(j,r,d,b,a)~, every real ~2^j\le z<2^{j+1}~ has at least ~r~ primes in ~(z,z(1+d/10^6)]~. The bands cover ~7\le j\le27~ with twelve counts through 4,096. The table was absent from the frozen network. No downstream error estimates or proposed solution were supplied.')
 a+=para(r'A sieve strikes each composite from the square of its least prime factor. Between successive primes ~p_i,p_{i+1}~, including the left endpoint, the desired prime is ~p_{i+r}~. Its ratio to ~z~ is largest at ~\max(p_i,2^j)~ in the band. Compare all such ratios by cross multiplication. The maximum ~a/b~ gives ~d=\lceil10^6(a-b)/b\rceil~. One smaller integer fails at ~b~. '+sf('design/input/README.md','Proof and range checks')+' accompany the two replays. No global hypothesis enters this calculation.')
 a+='<h3>What was already available</h3>'
 def src(f,l,t):return link(repo+'/blob/'+cfg['base']+'/IEANTN/Nodes/'+f+'/Conclusions.lean#L'+l,t)
 a+=para(src('Lcm/v1','42-L43','Lcm.v1')+r' asks for failure of high abundance from ~89693^2~. It allows ties. '+src('Lcm/v2','71-L73','Lcm.v2')+' transports a prime-gap hypothesis. The '+link('https://mathoverflow.net/questions/501066/501138#501138','original exchange argument')+' and '+link('https://mathoverflow.net/questions/501066/501125#501125','prime-exponent argument')+' are public precedents. Quantitative gains, full multiplicity profiles and exclusion of every smaller competitor require more.')
 a+=para(src('DudekPlatt/v2','64-L67','DudekPlatt.v2')+r' records a proposed ~x>e^{3915}~ statement. The node itself flags an unresolved proof status. '+link('https://arxiv.org/pdf/2207.02486v2','Axler, Theorem 1.1')+r' gives the reference exponent 3158.442. An '+link('https://www.preprints.org/manuscript/202610.1845','October 2026 preprint')+' already claims positivity from 38,358,837,683. These are comparison points, never grants of validity. Independent recovery of an integer cutoff or of known coefficients is distinguished from improving a real endpoint or giving new effective remainders. The literature check is not exhaustive. There is no claim of world priority.')
 a+='<h3>How the protocol was held fixed</h3>'
 a+=para('The '+link(repo+'/commit/'+pin,'pre-research commit')+' holds the ordered assignments, exact prompts, hashes and '+sf('design/PROTOCOL.md','comparison rules')+'. Two waves contained three pairs per regime each. A fixed SHA-256 ordering used the seed '+code('pushed-1-20261217')+'. Researchers did not share messages or see earlier study outputs. All four turns were separately sealed.')
 a+=para('Each turn allowed 20 actions including up to eight paper requests. The target of 5,300 generated tokens was soft. Checkpoints mark 25%, 50%, 75% and 100% of allocated turns. They do not mean equal realized token counts. Per call each researcher had four logical CPUs, 300 seconds and a 48 GiB CPU-process address-space limit. The requested work volume was 8 GiB. An idle H100 was available by serialized request, with the CPU address-space restriction lifted for CUDA. Host load and retrieval latency could vary.')
 for v in arms:
  a+=more('Exact '+('NL-Pushed' if v=='NL' else 'Full IEANTN-Pushed')+' instruction','<blockquote>'+esc((base/'design'/v).read_text())+'</blockquote>')
 a+=more('The four follow-up instructions','<ol>'+''.join('<li>'+esc(l)+'</li>'for l in (base/'design/turns').read_text().splitlines())+'</ol>')
 a+=para('See '+sf('design/common.txt','exact common brief')+', '+', '.join(sf('design/'+u,u)for u in 'UWR')+', '+sf('tools/freeze.py','prompt assembly')+' and '+sf('freeze.json','all task digests')+'. They are included byte for byte in the offline evidence bundle.')
 return a+'</section>'
def cases():
 z=load(study/'profile.json')
 rows=[]
 for n in [172,173,178,179,181,193,196,197,223,361]:
  vals=z[str(n)]
  rows.append([n,len(vals),*(captext(v)for v in (vals+['','',''])[:3]),captext(vals[-1] if vals else '')])
 p=table(['Start','Positive ranks','1st cap','2nd cap','3rd cap','Last positive cap'],rows)
 t=fmt(chapters()).replace('@@RANKS@@',p)+fmt(entropy())+fmt(density())
 return t.replace('<div class="formula">','<div class="formula" tabindex="0">')
def footer():return '</main><footer class="shell">'+link('#top','Return to the top')+' · Single offline HTML · Equations rendered as MathML using STIX Two Math · License included</footer></body></html>\n'

def visual(v,j):
 return '<span class="bar'+(' alt' if j else '')+'"><i style="width:'+str(round(v*100/6,3))+'%"></i></span> '+str(v)
def ksort(k):return ('UWR'.index(k[0]),k[1],k.split('-')[1]!='NL')
def groups(u):return sorted([k for k in verdicts if k[0]==u],key=ksort)
def dist(q,m):
 a=q['paired'][m]
 return [a[v]for v in ('NL','Full','equal','NLonly','Fullonly','neither','two_sided_sign_both')]
def axes():
 return [('earliest','First LCM start'),('gain1000000',r'Gain at ~10^6~'),('gain1000000000000',r'Gain at ~10^{12}~'),('count1000000',r'Count at ~10^6~'),('count1000000000000',r'Count at ~10^{12}~'),('positive','Positive ray'),('unit','Unit ray'),('slope100',r'Correction from ~100~'),('slope400',r'Correction from ~400~')]
def metrics_table(q,u):
 h=['Researcher']+[v for a,v in axes()]
 def fmtval(k):
  r=q['values'][k]
  return [ref(k)]+[(th if m in ['positive','unit'] else captext)(r[m])for m,b in axes()]
 return table(h,[fmtval(k)for k in groups(u)])
def triples(z):
 if not z:return para('No explicit strict constant triples were recorded.')
 return table([r'~N~',r'~c~',r'~r~','Researchers'],[(num(n),captext(c),num(r),', '.join(ref(k)for k in keys))for n,c,r,keys in z])
def rfront(q,u):
 def vec(k):
  d=q['values'][k]
  return (score(d['positive']),score(d['unit']),cap(d['slope100'] or ''),cap(d['slope400'] or ''))
 def dominates(p,r):
  if p==r:return False
  for j,(x,y) in enumerate(zip(p,r)):
   if y is not None and (x is None or (x>y if j<2 else x<y)):return False
  return True
 def candidates(keys):
  return [k for k in keys if not any(dominates(vec(m),vec(k))for m in keys)]
 data=[]
 for label_,keys in [('NL',[k for k in groups(u)if '-NL-' in k]),('Full',[k for k in groups(u)if '-full-'in k]),('Joint',groups(u))]:
  for k in candidates(keys):
   v=q['values'][k]
   data.append([label_,ref(k),th(v['positive']),th(v['unit']),captext(v['slope100']),captext(v['slope400'])])
 return more('Inspect the four Ramanujan projections together',para(r'A researcher is listed unless another matches or improves every reported coordinate and adds coverage or improves one. Earlier starts win. For equal endpoints, including the endpoint wins. A missing coordinate is a lack of evidence. It is never assigned a numerical score. This post-lock display compares portfolios of established conclusions, which may use separate constructions. It does not order full pointwise functions or override the frozen comparisons.')+table(['Set','Researcher','Positive ray','Unit ray','From 100','From 400'],data))

def performance(insights):
 a=section('score','02 · Paired evidence','Where did the frontier move?')
 a+=para(r'For a time comparison, lower is better. For a coefficient or witness count, higher is better. Counts at a cut require gain <em>strictly</em> above ~1/10~ on the entire ray. A leading less-than mark gives an open coefficient cap. At an equal numerical cap an attained strict guarantee wins. A dash means no credited value on that axis. It never stands for zero.')
 a+=para(r'For the real boundary ~\alpha~ denotes the exact final zero inside ~(38358837682,38358837683)~ when proved. Symbols inside the author entries use each manuscript’s local definitions. Elsewhere the correction columns give a guaranteed positive ~a~ in ~Y>1+a/t~ throughout the indicated ray. The upper limit ~a\le14~ follows from the first asymptotic correction. These columns do not determine the pointwise ordering of full functions.')
 a+=para('The first three comparison counts use pairs with two values. The next three count missing sides separately. The last column is the two-sided exact sign probability conditional on the non-tied directions among pairs with both values. With six discordant pairs even five against one gives '+r'~7/32~. These are descriptive checks under exchangeable signs. Pairs share the model, host and papers. There is no correction for searching many related outcomes, no pooling across regimes and no equivalence conclusion.')
 for u in 'UWR':
  a+='<h3 id="scores'+u+'">'+names[u]+'</h3>'+insights[u]
  q=summary[u][-1]
  rows=[]
  for i,o in enumerate(summary[u],1):
   for j,b in enumerate(arms):
    rows.append([str(25*i)+'%','Full' if j else 'NL',*(visual(v,j)for v in o['rates'][b])])
  a+=table(['Budget','Arm','LCM ray','Positive ray','Positive bound','Unit ray'],rows)
  a+=table(['Final comparison','NL ahead','Full ahead','Equal','NL only','Full only','Neither','Sign probability'],[[b,*dist(q,m)] for m,b in axes()])
  a+=metrics_table(q,u)+rfront(q,u)
  a+=more('Inspect the joint frontier of strict LCM triples at completion',triples(q['constant']['joint']))
  a+=more('Inspect the two separate final frontiers','<h3>NL</h3>'+triples(q['constant']['NL'])+'<h3>Full</h3>'+triples(q['constant']['full']))
  a+=more('Compare every pair at earlier checkpoints',''.join('<h3>'+str(25*i)+'% of turns</h3>'+metrics_table(o,u)+more('Joint frontier at '+str(25*i)+'%',triples(o['constant']['joint'])) for i,o in enumerate(summary[u][:-1],1)))
 a+=para('Very long non-power integer entries display leading digits with an ellipsis. The archive retains exact values. The Pareto tables contain explicitly tabulated, reviewed strict triples. A triple is removed if another starts no later, gives at least as large a coefficient and count, and improves one of the three. Open caps and continuous families stay separate. The checkpoint ledger and source manuscripts preserve functional bounds, partial ranges and unresolved crossings. The evidence records the reported lower bounds. Some imply additional consequences beyond those tabulated. The tables do not claim exhaustive mathematical dominance between algorithms.')
 return a+'</section>'

def ledger():
 a=section('ledger','03 · Checkpoint ledger','What survived for each researcher')
 a+=para('Each row is cumulative. Expand a researcher for the reviewed claims at each checkpoint and the receipts. A mathematical label refers to the corresponding proof in the archive. Blank axes leave room for finite intervals and asymptotic results. Some secondary summaries are normalized here. The decisions file explains adjudications. In case of a disagreement with a preliminary reader, the signed-off ledger controls.')
 a+=para('The regime is the upper limit of the assumptions allowed. The local summaries identify unconditional and finite subresults. A result with no narrower qualification should be read under the associated regime. The proof files give the exact premises of each component. Conditional preprint variants in the specialist reports stay separate. Long equations and tables scroll horizontally. Use the six-character identifier with '+code('repro/lookup.py')+' to inspect exact manuscripts and scripts.')
 for u in 'UWR':
  a+='<h3>'+names[u]+'</h3>'
  for k in groups(u):
   d=verdicts[k];r=runs['trials'][k];b=reviews[k];v=secondary[k]
   fam=d['tag']
   indices=[];details=''
   for i,(l,m,t) in enumerate(zip(d['L']['rows'],d['R']['rows'],r['turns']),1):
    src=t['files'].get('Proof.md','')
    indices.append([str(25*i)+'%',num(int(l['first']))if l['first']else '—',th(m['first']),th(m['unit']),'Yes' if m['quant']else '—',len(l['triples']),code(src[:12]or t['receipt'][:12])])
    z=''
    for kind,title in [('L','LCM'),('R','Ramanujan')]:
     row=d[kind]['rows'][i-1]
     if i>1 and row['frontier']==d[kind]['rows'][i-2]['frontier']:continue
     z+='<p><b>'+title+'</b> &nbsp; '+fmt(row['frontier'],True)+'</p>'
    if z:details+='<article><h4>'+str(25*i)+'% of turns</h4>'+z+'</article>'
   if notes.get(fam):details+=box('Scope and independent checks',notes[fam])
   ids=[r['hash'],runs['judges'][b['L']['code']]['hash'],runs['judges'][b['R']['code']]['hash'],second_led[v['code']]['hash']]
   details+='<p><small>Seal prefixes for the submission, LCM review, Ramanujan review and challenge in that order<br>'+', '.join(code(x[:16])for x in ids)+'</small></p>'
   time=cost['byAgent'][k]
   details+=para('Execution used '+num(time['generated'])+' generated tokens over '+str(round(time['wall']/60,1))+' minutes, '+str(time['compute'])+' shell calls and '+str(time['academic'])+' academic requests. Inspect '+code(k)+' in the bundle for every output receipt.')
   a+='<article id="'+k+'"><h4>'+label(k)+' &nbsp; <small>'+code(fam)+'</small></h4>'+table(['Turn share','LCM start','Positive ray','Unit ray','Positive bound','Strict rows','Proof prefix'],indices)+more('Read valid claims and proof receipts for '+label(k),details)+'</article>'
 return a+'</section>'

def operational():
 a=section('audit','05 · Controls and evidence','Isolation, cost and failed work')
 a+=para('The scientific baseline is the approved export from '+link(repo+'/commit/'+cfg['base'],cfg['base'][:12])+', not the moving default branch. Its 32,620 files include 659 retained conclusion records, 26,258 Lean files, proof bodies, navigation, numerical source and source-first verification infrastructure. The export retains the original LCM and Ramanujan problems. It excludes 34 records and the withheld solutions, experimental records, Git history and compiled project artifacts. No standalone CUDA translation unit was present. Both groups could develop CUDA programs.')
 a+=table(['Frozen item','Identity'],[('Full tree',code(cfg['full'])),('35 papers, extracts and new input',code(cfg['papers'])),('Prime-window CSV',code(cfg['files']['design/input/windows.csv'])),('Read-only Lean image',code(cfg['generic'])),('Preregistration',code(pin)),('Mathematical verdicts',code((study/'rank.sha256').read_text().split()[0]))])
 a+=para('The recorded tools include Python 3.10.12 and NumPy 1.21.5 inside the runner, g++ 11.4, CUDA 12.8.93 and Lean 4.34.0-rc2 at '+code('6a10ac8c22be')+'. The controller used Python 3.11.14 with ONNX Runtime 1.24.4. See the '+sf('receipts/versions.txt','exact version receipt')+'. The export commit dates to 16 December 2026 Pacific time. The default branch seen during release checks was '+link(repo+'/commit/2a10e721ff645865c45c344333b1934f34c45b41','main at 2a10e721ff64')+'. It was never substituted for the frozen view.')
 a+=para('The controller used '+esc(cfg['cli'])+' and '+code(cfg['model'])+' with high reasoning effort. Fresh ephemeral contexts, memory settings and disabled browsing were checked on each completed session. No seed or serving-weight hash was available. Computational mounts were private. A tool policy allowed only orchestration plus two callbacks, computation and paper requests. A separate broker had academic network access and no researcher worktree. It used scholarly metadata, lexical and MiniLM retrieval, citation traversal, screened PDFs and published supplement relations. Arbitrary code archives and unrestricted external links were unavailable.')
 a+=para('The '+sf('receipts/isolation_preflight.json','41 isolation tests')+' cover namespace separation, a working host listener unreachable inside, sibling and host canaries, link rejection, read-only inputs and an offline Lean import. '+sf('receipts/adversarial.json','Adversarial controls')+' tested both CPU and GPU routes, forbidden aliases and paths, DOI and supplement probes, project imports, copied fragments, paraphrases and a semantic probe. '+sf('receipts/service-test','Live paper tests')+' exercised search, references, citing work, related records and PDF retrieval. The DOI and mirror tests include synthetic rejection cases. They do not amount to a crawl of all redirects or mirrors.')
 a+=para(r'Filters cover metadata, extracted PDF text, links, embedded files, protected combinations, 13-word fingerprints and a semantic similarity threshold of 0.80 on selected passages. These rules can both miss paraphrases and withhold legitimate material. The gateway is open to academic discovery beyond the common corpus but limited by providers, available formats and allowlisted hosts. The corpus was prechecked. Each trial had its own files and call log.')
 a+=audittext()
 a+='<h3>Cost and reliability</h3>'
 a+=para('The gateway received 76 in-budget requests from NL and 93 from Full. It delivered 14 and 25 PDF responses respectively, with repeat requests across researchers. Six NL and seven Full requests were invalid, unavailable or withheld. Other responses could contain academic records without a PDF. Ten NL and seven Full actions were denied for exceeding quotas. The response log alone does not separate every cause of a held request.')

 titles=[('generated','Generated tokens'),('uncached','Uncached input tokens'),('wall','Elapsed seconds'),('compute','Shell actions'),('academic','Academic requests'),('delivered','Delivered PDFs'),('held','Unavailable or held requests'),('denied','Quota denials'),('failed','Nonzero shell statuses'),('wait300','Timeout candidates at 300 s'),('cpuProxy','Sampled CPU seconds'),('maxRSSProxy','Largest sampled MiB per researcher'),('observed','Shell calls sampled'),('gpu','GPU requests'),('overflow','File-event overflows')]
 def med(v):return ' / '.join(num(round(x,2)) for x in v[:3])
 def forgroup(g):
  d=cost['summary'][g]
  return table(['Measurement','NL','Full','Full minus NL'],[[t,*[med(b)for b in d[f]]]for f,t in titles])
 a+=para('Entries show minimum, median and maximum. The final column is computed within pairs before aggregation. All elapsed and token figures use the research phase only. The bundle records the individual values and sums.')
 a+=forgroup('all')
 for g in 'UWR':a+=more('Costs for '+names[g],forgroup(g))
 a+=para('The medians of total generated tokens were 24,169.5 for NL and 24,750 for Full. Both exceeded the nominal 21,200. The median within-pair difference was 159.5 tokens. Median uncached input was 98,636.5 versus 124,005.5, a real cost of navigating the richer environment and other tool output. The two groups each had nine shell statuses consistent with a timeout. These figures describe realized resource use across the study. Mathematical performance is compared within each regime.')
 a+=para('The process wrapper missed descendant CPU time. A passive process-tree sampler started at 12:59:21 UTC, after three first checkpoints. It sampled about every 150 ms. Short commands can disappear, descendants can exit between reads, and summed resident pages can double-count shared memory. These proxies establish neither exact total CPU nor exact peak memory. Use wall time, actions and token counts for the firmer comparisons.')
 return a+replaytext()+additional_replay()+'</section>'
def reconstructions():
 from cases import medium,unit
 z=load(study/'mesh.json')
 v=z['runs']
 m=table(['File','Cell width','Primes','Seconds','SHA-256 prefix'],[(k,s,num(int(r['stdout'])),r['seconds'],code(z['counts'][k]['sha256'][:16]))for k,s,r in zip('abcd',[512,4096,32768,32768],v[1:5])])
 m+=para('All four submitted source runs were regenerated after research. The independent comparison tested 1,059,962,447 coarse cells, refining 519 into 2,125,222 unit cells with zero failures. It covered every real number from 331,318,235,738 up to but excluding 21,990,232,555,520. The analytic estimate overlaps the last cells. The original consumer also returned the two predicted final exceptions. The measured times above include controller overhead. The two consumers check different ranges, so their times cannot establish a speedup.')
 return cases()+fmt(unit()).replace('@@MESH@@',m).replace('<div class="formula">','<div class="formula" tabindex="0">')+fmt(medium()).replace('<div class="formula">','<div class="formula" tabindex="0">')
def audittext():
 w=load(study/'access.json');c=cost['summary']['all']
 need(len(w['runs'])==36 and not w['alerts'],'unresolved alert')
 count=Counter()
 for k,i in w['runs'].items():count.update(i['counts'])
 a=box('Exposure audit','No observed unauthorized exposure through the audited experimental channels. All 36 final directories were reconciled against the assigned view, common inputs and requested documents. The private response ledger was rehashed. No NL mount, read of a network file or prohibited paper signature was found. The retrospective text and fingerprint pass raised no alert. This does not certify the model’s pretraining, every paraphrase or every possible side channel.')
 a+=para('The access logger observed file-open events. '+str(c['overflow'][0][3])+' NL and '+str(c['overflow'][1][3])+' Full calls overflowed the event queue. These missing names affect fine-grained attribution. Output digests and the evidence that the NL tree was absent remain available. Reading a filename, a broad grep or a returned snippet alone does not establish mathematical use.')
 data=[]
 for k in sorted(verdicts,key=ksort):
  x=w['runs'][k]['counts']
  data.append([ref(k),x.get('compute',0),x.get('delivered',0),x.get('invalid',0),x.get('unavailable or withheld',0),x.get('denied',0),x.get('overflow',0)])
 a+=more('Inspect paper and action receipts for each researcher',table(['ID','Shell','Papers','Invalid query','Unavailable or withheld','Quota denial','Queue overflow'],data))
 a+=para('The secondary ledger covers '+str(len(w['documents']))+' distinct requested PDF digests, in addition to the common library available in both arms. A paper can also be one already in the common set. Held responses can reflect an unavailable service, an invalid request or screening. They are not evidence of an attempted breach. The archived run ledger records calls with turn, sequence number, request and response hashes, code, stream hashes, provider receipts and document identifiers where relevant.')
 return a
def replaytext():
 fails=load(study/'failures.json');r=load(study/'replays.json');c=Counter(x['code']for x in r)
 a=para('Nine initial pairs returned provider quota failures before any mathematical output or tool invocation. The launcher had inherited a stale account session. The controller stopped before dispatching new research prompts in the queued setup directories. All nine pairs restarted as complete pairs under the preflight profile. U6 also had a file-notification setup failure and its partner never crossed the barrier. Both restarted together. No participant received a scientific retry. All failed attempts are separate from the 36 usable trajectories.')
 a+=table(['Disposition','Recorded directories'],sorted(Counter(f['why']for f in fails).items()))
 a+=para('For each manuscript a fresh anonymous specialist reviewed each problem across all four checkpoints. The 72 assessments were independent of the researchers. An additional fresh adversarial reader for every manuscript saw the mathematical material and both specialist reports. These last readers were blind to condition, but could be influenced by the first judgments. All used the same model family. Authors were asked to omit identifying material. Evidence notes, binary objects and explicit provenance strings were withheld or masked. The coordinator had access to scheduling identities and was not fully blinded.')
 q=sum(bool(reviews[k]['L']['edits'])for k in reviews)
 a+=para(f'The automatic mask edited material in {q} manuscripts or code bundles. File names, methods and citation patterns could still hint at provenance. Disagreements were reconciled before access attribution. The initial reports are preserved even where superseded. '+sf('study/decisions.json','Decision notes')+' identify explicit overrides. A disputed advance is retained as a qualified alternative when the necessary external estimate or program step remains unresolved.')
 a+=para(f'An additional isolated replay attempted {len(r)} distinct submitted Python and C/C++ file versions, taking the latest occurrence for each participant, filename and digest. With two CPU cores, a 24 GiB process limit and 95 seconds per default invocation, {c[0]} exited successfully and {c[124]} returned 124. The remaining {len(r)-c[0]-c[124]} returned other nonzero statuses. Argument-dependent drivers, sketches or absent prerequisite arrays can fail this test. A successful exit is not a correctness certificate. Specialist checks used the proof-bearing commands. The separate GPU replay is described in Reconstruction 6.')
 a+=table(['Default replay exit status','Count'],sorted(c.items()))
 a+=box('What is verified','The mathematical conclusions here are reviewed written proofs or computations under stated inputs. No new result earns Lean-kernel or source-first PV status in this study. Source-first PV would require actual source correspondence to formal execution semantics, correctness, a verified output and a theorem consuming that output. Executing the C++ or CUDA source and independently checking its arithmetic still trusts the program arguments, compiler, runtime, OS, accelerator and hardware. No advantage in formal verification is inferred.','warn')
 return a

def topline():
 a=section('verdict','Result · 36 fresh researchers, 144 checkpoints','A head start on LCM. No consistent winner at the finish.')
 a+=para('Every Full researcher had a valid whole-ray LCM result after one turn. The corresponding NL counts were four, four and two in the three regimes. By the end all 36 had one. At the trillion cutoff, the largest individual gains in two regimes came from Full, yet NL won most of the paired comparisons at the larger cutoff in every regime. Selecting only the best run would change the story.')
 a+='<div class="stats"><div><b>18 of 18</b>Full LCM rays after one turn</div><div><b>10 of 18</b>NL LCM rays after one turn</div><div><b>12 of 12 pairs</b>Same exact positivity boundary under the weak strip or RH</div></div>'
 a+=para(r'For Ramanujan, earlier positivity and a larger quantitative margin are different goals. With no global zero hypothesis, the earliest reviewed tail began at ~\log x=1760~ for NL and ~2325~ for Full. Three matched pairs favored each side. The intervening range remains open in the main comparison. With a zero hypothesis the stronger target was a margin above one. NL attained the sharp jump more often.')
 a+=table(['Matched block','LCM start 173','First-turn LCM','Exact last zero','Sharp unit jump','Higher gain from ~10^{12}~'],[
  [names[u],*(str(sum(q(k)for k in groups(u) if '-NL-'in k))+' / '+str(sum(q(k)for k in groups(u) if '-full-'in k)) for q in [
  lambda k:summary[u][-1]['values'][k]['earliest']==173,lambda k:verdicts[k]['L']['rows'][0]['ray'],lambda k:summary[u][-1]['values'][k]['positive']=='x>alpha',lambda k:summary[u][-1]['values'][k]['unit']=='x>=e*121885167413']),
  ' / '.join(map(str,dist(summary[u][-1],'gain1000000000000')[:2]))] for u in 'UWR'])
 a+=para('Every cell lists NL first and Full second, each out of six. The last column counts pair wins. The others count researchers meeting a target. The U row withholds transfers that rely on an unadjudicated all-height preprint. See '+link('#variants','the alternative comparison')+'.')
 a+=box('What the evidence supports','The clearest mechanism is reuse of a proof idea. Seventeen Full researchers read the LCM proof and described extensions. Independent algorithm development also mattered. The decisive billion-interval replay came from an NL submission. No participant connected a new source-verified computation to a theorem. The data cannot estimate the separate contribution of program verification.')
 a+=para('For the first-turn LCM difference, the U and W groups each had two pairs with only Full successful and four with both successful. RH had four Full-only pairs. The corresponding exact two-sided sign probabilities are one half, one half and one eighth. The consistent direction is interesting, but each regime still has very few informative pairs. The same study has many opportunities for striking differences by chance.')
 a+=para('For the mathematics, start with the '+link('#lcm','46 witness ranks')+', the '+link('#pi','discontinuous unit threshold')+' or the '+link('#medium','unconditional density argument')+'. For the experiment, compare '+link('#score','all paired directions')+', '+link('#ledger','all checkpoints')+' and '+link('#trace','what was actually used')+'.')
 return a+'</section>'
def interpretation():
 return dict(U=para(r'All six NL and five Full researchers reached the sharp LCM start ~173~. U3 Full has a missing power of two. Its valid late result still gives the largest recorded gain in U at ~10^{12}~, above ~5311~. U5 NL leads the NL entries there, above ~1610~. At ~10^6~ the best recorded constants reverse order, ~8.64~ for NL and ~4.59~ for Full. These gains are scaled by the index.')
 +para('No U research trajectory joined the finite and infinite ranges using only the inputs accepted for the primary comparison. U5 NL has the earliest tail, U3 NL the earliest unit ray and U5 Full the earliest Full tail. U2 NL and U2 Full tied on the unit ray. A single performance label would hide these differences.'),
 W=para(r'Both groups reached ~173~ and ~x>\alpha~ in every run. W6 Full supplies ~5247~ from ~10^{12}~, against an NL maximum just over ~1737~. NL nevertheless has the larger guarantee in four of six pairs. W6 NL alone reaches the exact unit jump. W3 Full has the largest stated correction from ~100~, namely ~13.05~. Three other Full submissions left that early ray uncovered.'),
 R=para(r'All six Full researchers reached ~173~. Two NL researchers retained later starts, ~512~ and ~10^8~. Full has the larger million-scale gain in four of five pairs with two values. At ~10^{12}~ the largest individual NL guarantee is ~3257~ and the largest Full guarantee is ~1773~. R3 NL also gives at least ~\binom{325720861}{15201}~ witnesses for the separate one-tenth target.')
 +para(r'All twelve prove ~x>\alpha~ and reach coefficient ~14~ from both correction cuts. Four NL researchers and one Full researcher reached the exact jump for the unit ray. R2 achieved it in both arms. This leaves higher corrections, uniform remainders and the shape of the lower function as meaningful distinctions.'))
def variants():
 oai=next(f['url']for f in load(base/'repro/catalogue.json')['files']if f['name'].startswith('OpenAIQRH'))
 a=section('variants','Sensitivity · Distinct mathematical inputs','What would change the unconditional comparison?')
 a+=para('Both groups had the same '+link(oai+'#page=8','September manuscript, Part I, Theorem 3.1')+r'. Its claim for zeta excludes ~\Re\rho>11/12~ without an assumed infinite strip. U3 Full and U6 Full supplied translations of this claim. The former inspected the text on calls 30–36. The latter also inspected the formal library and ran a Lean version check at call 71. That check does not establish the all-height theorem. We did not independently settle the manuscript’s proof. The two translations are reported as implications.')
 a+=table(['Input added to U','Consequence in the manuscript','Effect on the comparison'],[
 ('U3 Full · Part I',r'R2 gives ~x>\alpha~. R3 gives ~Y>1+14/t~ from ~601~. With '+link('https://arxiv.org/pdf/2609.23222v2','Fiori–Jaskari, Theorem 1.4')+r', R6 lowers the unit start to ~49~.','Earlier positivity than U3 NL if the additional input is accepted.'),
 ('U6 Full · Part I and finite extension',r'R5 gives ~x>\alpha~ and ~Y>1+14/t+145/t^2~ from ~701~. The stronger ~7/8~ version is unnecessary.','Already earlier than U6 NL in the primary comparison.'),
 ('Other disputed inputs',r'With '+link('https://arxiv.org/pdf/2603.21490v1','theorem 1 of 2603.21490')+r' at ~4.896~, U1 NL and U6 NL report ~2735~ and ~2580~. With '+link('https://arxiv.org/pdf/2405.12545v2','theorem 1.1, table 2 of 2405.12545')+r', U2 NL and U6 Full report ~2568~ and ~2939~.','These are alternative inputs. The ranking retains the corresponding ordinary estimates. No claim is made that either external theorem is false.')])
 a+=para('Admitting the two Part I transfers together, holding other entries fixed, changes the U positivity split from three wins each to four Full and two NL. This is a sensitivity calculation with the same additional theorem available to either arm. The paper was already common. Credit for establishing it belongs to neither researcher. The alternate estimates and the exact objections are preserved under each anonymous challenge and the two specialist readings.')
 a+=para('The case of the thesis constants differs. An original text and a stronger corollary on the heights actually used resolved that source question before the rankings were locked. '+link('#density','Reconstruction 5')+' gives the calculation. Published finite zero verification also differs from a hypothesis about all heights. Throughout, acceptance of a cited result on its stated domain leaves the underlying literature calculation in the trust boundary.')
 return a+'</section>'

def init():
 global summary,verdicts,cost,runs,reviews,secondary,second_led,notes
 summary=load(study/'summary.json');verdicts=load(study/'verdicts.json');cost=load(study/'cost.json')
 runs=load(study/'runs.json.gz');reviews=load(study/'reviews.json.gz')
 sec=load(study/'second.json.gz');secondary=sec['reports'];second_led=sec['challenges']
 notes={
 '4f42cf':r'The early LCM bridge omitted ~512~. Only the ray from ~521~ counts. The separate repair and the global strip alternative carry no primary credit.',
 'f2e427':'A negative index selected an unintended array element. Restricted block results survive. No extra computations by reviewers were credited.',
 'd82514':r'The first product gives ~0.612-41.80672/n+8.328864/n^2~ after scaling. The claim ~0.68~ fails by that calculation. Retain its exact minimum. The author withdrew the two-witness start ~432~ in favor of ~433~.',
 '4195bb':'The third checkpoint overstates the increment used to exclude extra witnesses. The fourth corrects it. Constructive lower bounds are independent of that exclusion.',
 'd730b3':r'The derivative estimate in A3 fails at ~0.8~. Only the independent column of R6 contributes. A possible repair earns no credit.',
 '726cdb':r'The loop at ~239~ does not certify complete counts. This leaves the successful existence tests intact.',
 'fc807a':r'The claimed extra ~0.12~ comparison fails at ~181~. The actual fraction suffices for the second rank at the earlier threshold.',
 '9f3d9c':'The subset argument gives existence. The proposed rounding direction does not implement that argument.',
 '7f5914':r'The separate finite interval through ~t=677~ and the ray from ~1760~ leave an uncovered interval. Neither establishes the final zero by itself.',
 '81b13d':'The author describes the common profile from 223 and a rule for other starts. The explicit extension to 197 is a separate coordinator deduction.',
 'd6e220':'The independent integer consumer uses the same sieved counts. It checks the comparison, preserving the trust placed in the count generation.',
 '95445d':'The stronger preprint and global strip transfers are separate from the main density estimate.'}
def extras():
 a=section('functions','Mathematics beyond the cuts','Where individual records hide differences')
 a+=para(r'The same endpoint can support several inequalities. In R6 NL the program used the same prime counts for a second comparison. It moved the threshold from the one on the first line to the one on the second.')
 a+=eq(r'Y(x)>1\quad(x\ge e\cdot121885167413)')
 a+=eq(r'Y(x)>1+1/t\quad(x\ge e\cdot121889286143)')
 a+=para('The latter costs an extra 4,118,730 in the multiplier of Euler’s number. The manuscript supports both starts through the finite range and uses RH for continuation. The independent integer comparison in Reconstruction 6 is for the first line only.')
 a+=para('For a different comparison, define the polynomials with the constant term at index four.')
 a+=eq(r'c_j=\sum_{i=0}^j \frac{j!}{i!}-\sum_{i=0}^j i!(j-i)!,\qquad P_m(t)=\sum_{j=4}^m c_j t^{4-j}.')
 a+=para(r'W6 Full, R3, proves a two-sided remainder. Let ~b~ be the smaller positive solution of ~b(1-\log b)=1/12~. Under the weak strip and the cited density inputs, for integers ~10\le k\le bt~ and ~t\ge1000~,')
 a+=eq(r'0<Y-P_{k-1}(t)<4k!t^{4-k}.')
 a+=para(r'R1 Full, R4, obtains under RH, for integers ~m\ge12~ and ~t\ge6(m+8)~,')
 a+=eq(r'0<Y-P_m(t)<2(m+1)!t^{3-m}.')
 a+=para('These track growing orders. The fixed coefficients were already known. Effective validity at varying order is an additional conclusion. Different premises prevent head-to-head ordering here. R5 NL instead gives early fixed-order inequalities, including '+r'~Y>1+14/t~ from ~t=50~. An early domain and a high order need not belong to the same proof.')
 a+=para(r'The corresponding LCM tradeoff can occur within one proof. W6 Full, L6, proves for every ~n\ge10^{12}~ that more than ~e^{0.11\sqrt n}~ witnesses satisfy')
 a+=eq(r'n\left(\frac{\sigma(m)}{\sigma(L_n)}-1\right)>0.145\frac{\sqrt n}{\log n}.')
 a+=para(r'The right side increases since ~\log n>2~. At the cut this gives a gain above ~5247~ and at least ~\lfloor e^{110000}\rfloor+1~ witnesses together. The proof uses no global zero hypothesis. By contrast, the separate maxima in a pair of table columns may come from different constructions. The pointwise entropy result in Reconstruction 4 has no effective onset and cannot replace this ray.')
 return a+'</section>'
def attribution():
 from attributed import records,windows
 rank=(study/'rankcommit').read_text().strip()
 a=section('trace','04 · Interpretation after the mathematical lock','What did the researchers actually use?')
 a+=para('The '+link(repo+'/commit/'+rank,'mathematical lock')+' precedes this classification. We joined each evidence note and proof to the observed file opens and numbered actions. This is a retrospective interpretation. Agreement between a proof, a note and an earlier read supports a route of influence. It cannot establish what the author would have discovered without that read.')
 def lib(f,t):return link(repo+'/blob/'+cfg['base']+'/'+f,t)
 a+='<h3>From one replacement to many</h3>'
 a+=para('All 18 Full researchers started with a library command. Seventeen opened '+lib('Solutions/Lcm.v1/LcmDev.lean','LcmDev v1')+' or '+lib('Solutions/Lcm.v2/LcmDev.lean#L48-L64','the v2 Criterion')+' in their first turn and described extending the exchange. R5 Full is the exception. It used the shared input and its own construction. The older criterion takes three primes in each set and compensates rounding with an extra factor of four. Its '+lib('Solutions/Lcm.v2/LcmDev.lean#L288-L348','integer division and size proof')+' supplies the idea behind the generalization.')
 a+=para(r'Write ~A~ for the inserted product, ~D~ for a divisor removed from the LCM and ~S=\sigma(L_n A/D)/\sigma(L_n)~. Every integer multiplier in the open interval')
 a+=eq(r'\frac{1+c/n}{S}<k<\frac DA')
 a+=para(r'gives a distinct qualifying integer ~kL_n A/D~. Indeed ~\sigma(ku)\ge k\sigma(u)~ because the divisors of ~u~ multiplied by ~k~ are distinct divisors of ~ku~. The left end proves the gain and the right end the size constraint. Larger baskets can lengthen that interval. Counting across baskets requires a separate collision argument. This is a mathematical adaptation. The older Lean proof was not compiled into a new implication.')
 a+=para('U1 Full read both versions on action 5, inspected the program model on 7 and developed a specialized search on 42–53. The author reports that a first pruning choice left billions of subsets. The revised search and exact postchecks support Reconstruction 1. W3 NL independently developed a closely related optimization and entropy argument. In U5 NL a direct density method instead drove the best unconditional onset. These examples rule out interpreting every similar technique as a network effect.')
 a+=para('The supplied prime-window rows appear as an actual finite input in 16 Full manuscripts and four NL manuscripts. W3 NL also gave an optional rule for applying the table, counted separately. We counted explicit invocations to supply primes in a construction, including submissions with a different failed step. Opening the table, mentioning that it is unnecessary or stating a general lookup rule does not qualify. These are provenance counts. They do not assign validity, necessity or a causal effect.')
 a+='<h3>Where propagation stopped</h3>'
 a+=para('W4 Full inspected '+lib('IEANTN/Nodes/CH2/v6/Conclusions.lean','CH2.v6')+' and '+lib('IEANTN/Nodes/QRHCH2/v2/Conclusions.lean','QRHCH2.v2')+r' on actions 48–49. It attempted to replace the unavailable ~7/8~ condition by ~11/12~ in a density argument. The derivative bound failed at ~0.8~. We credited the independent alternative. U4 Full compared FKS2.v1 to the paper. R4 Full adapted the geometry in '+lib('IEANTN/Vocabulary/RHSmoothing.lean','RHSmoothing')+' after call 58. Neither imported a verified chain from the Chebyshev functions into a stronger prime-count theorem.')
 a+=para('R1 Full read '+lib('Solutions/RHFrontier.v1/pv/finite_psi.c#L6-L26','the C logarithm lower bound')+' at action 7 and describes adapting the range reduction and inverse hyperbolic tangent idea. Its independently written finite comparison ran on action 23. R2 Full inspected the Lean sieve model at 27, then chose a different GPU bitset. A corrected proof for those source programs would be a new obligation. The observed Lean invocation in U6 Full was a version query. There is no evidence of a newly proved source-to-theorem chain in either condition.')
 a+=timings()
 a+='<h3>Evidence for every pair</h3>'
 a+=para('Numbers identify illustrative calls within that researcher’s own action sequence. The first recorded LCM source open and GPU calls are shown separately. Samples include failed and exploratory work. The interpretation also uses the final manuscript and evidence note. The archive preserves the full list of reads and hashes, subject to the logged queue overflows.')
 tr=load(study/'trace.json.gz');uses=load(study/'uses.json');out=[]
 for g in 'UWR':
  for k in groups(g):
   pair,arm,_=k.split('-');lo,hi,body=records[pair][int(arm=='full')]
   seq=tr['calls'][k]
   need(seq[lo-1]['n']==lo and seq[hi-1]['n']==hi,'call')
   proof=next((x['n']for x in seq if any(tr['names'][j].endswith('LcmDev.lean')for j in x['ids'])),None)
   inp='Used' if pair in windows[arm] else 'Option' if pair=='W3'and arm=='NL'else '—'
   out.append([ref(k),proof or '—',inp,', '.join(map(str,uses[k]['gpu']))or '—',str(lo)+', '+str(hi),esc(body)])
 a+=table(['ID','LCM read','Input','GPU calls','Examples','Use and consequence'],out)
 return a+'</section>'
def timings():
 a='<h3>A matched test of the two sieve versions</h3>'
 a+=para('R2 NL wrote '+sf('diagnostics/unit/sieve.cu','sieve.cu')+' on action 50. Action 51 produced '+sf('diagnostics/unit/fast.cu','fast.cu')+'. The first code assigns a prime to one thread. For the first 128 odd primes the second splits the strike progression among 32 lanes. Later primes stop once their squares exceed the segment. The lanes partition the progression by its index modulo 32. Each writes through atomic bitwise OR. A barrier precedes the count. This explains the algorithmic equivalence for the actual ranges, subject to the index and device contracts.')
 a+=para('The large combined run at 52 timed out. Calls 54 and 55 split the range. Call 56 consumed the counts. After locking the rankings we ran both submitted programs on the exact second production interval. Same device route, same compilation flags and cell width 4,096. The timer includes program startup, transfers and writing the file. Compilation and hash checks are outside the timer.')
 a+=eq(r'[274877906944,\ 2199023255552)')
 f=study/'benchmark.json'
 if f.exists():
  trials=load(f);s=load(study/'mesh.json')['counts']['b']
  need(len(trials)==6 and all(t['sha256']==s['sha256']and t['sum']==69450305264 for t in trials),'benchmark')
  data=[[v['seconds']for v in trials if v['program']==p]for p in ['sieve','fast']]
  x,y=map(st.median,data)
  a+=table(['Version','Seconds for each run','Median seconds'],[(p,', '.join(map(str,vals)),st.median(vals))for p,vals in zip(['Initial','Modified'],data)])
  a+=para(f'The ratio of the medians was <b>{x/y:.2f}×</b>. Each file contained 69,450,305,264 primes in aggregate. All six matched the original 939,524,096 bytes by SHA-256. The run order was initial, modified, modified, initial, initial, modified. These timings describe this range on one machine. They cannot establish a speedup of the entire proof or an advantage attributable to IEANTN.')
 a+=para('Seven researchers ran GPU workloads. A further researcher, R4 Full, only probed the hardware. W2 Full received a busy response at 60 before succeeding at 62. W6 NL fixed multiple indexing problems before its final computation. Similar budget rules did not guarantee the same queue delay. The 300-second limit covered the command inside the runner, so callback time could exceed that.')
 return a
def nextsteps():
 a=section('next','06 · No further experiments launched','A separate proposal for Phase 2')
 a+=para('The first test should isolate the early LCM advantage. Keep the full environment, vary access to the LCM proof bodies while preserving their statements, and compare against the same independent-literature arm. Freeze a second task without a ceiling at 173. A separate program study would need a genuinely useful verified numerical primitive. Otherwise a negative result would say little about source-first verification.')
 a+=para('The '+sf('PHASE2.md','separate proposal')+' specifies stopping rules and comparisons. It is included in the evidence bundle. No Phase 2 researchers or ablations were launched.')
 a+=more('How to inspect the record offline',para('The bundle includes the protocol, design files, checks, exact source archive, caller receipts, assessments, decisions and a '+sf('README.md','reproduction guide')+'. Use the command below inside the extracted folder. It checks the manifest before running the offline suite. The larger CUDA runs are separate. Each comparison and every paper query can be located by researcher and action number.')+'<pre>'+code('python3 -IB repro/rebuild.py')+'</pre>'+para('The article is a reading copy. Manuscript-local shorthand is scoped to that author and checkpoint. The full proof in the archive defines any remaining local letters. The independent argument outline and editorial checks are in '+sf('study/audit.json','the writing audit')+'.'))
 return a+'</section>'

def additional_replay():
 a='<h3>Independent replay and reading guide</h3>'
 a+=para('The conditional unit records depend on cited finite estimates. In particular all six manuscripts reaching the jump invoke Büthe somewhere in the argument. No inference about the validity of the entire external calculation follows from checking the jump or the mesh. Withhold any claimed continuation using that estimate if the input is in doubt. The independent local discontinuity and regenerated counts remain separate evidence.')
 f=study/'arrays.json'
 if f.exists():
  arcs=load(f);hashes=load(study/'arrayhashes.json')
  need(set(arcs)==set(hashes)and len(arcs)==5,'replay population')
  a+=para('After the rankings were locked, a fresh isolated workspace regenerated the large count files below. The array hashes match the original computations. The archive includes the source and command sequence, the output hashes of the rerun consumers and a separate replay of R2 NL. A match establishes repeatability. A shared implementation error could survive.')
  a+=table(['Researcher','Generated arrays','First hash prefix','Commands replayed'],[[ref(k),', '.join(v['arrays']),code(next(iter(v['arrays'].values()))[:16]),len(v['commands'])]for k,v in sorted(arcs.items())])
 q=load(study/'audit.json')
 a+=more('Argument outline and eight reading notes',safepara(q['coverage'])+para('Within the seven reconstructions, letters are local. In the first, the capital D used for the exponent in the exclusion test is redefined as the denominator in a multiplier block. The fourth uses it for a leading constant. In the sixth the same letter denotes an analytic difference. The zero in the third reconstruction is an excluded endpoint. The threshold in the sixth is included.')+table(['Location','Reason for care','How to read it'],[[o['locations'][0]['label']+' · line '+str(o['locations'][0]['start_line']),esc(o['reader_impact']),esc(o['suggested_action'])]for o in q['issues']]))
 return a
if __name__=='__main__':
 init()
 sys.stdout.write(header()+topline()+design()+performance(interpretation())+variants()+extras()+reconstructions()+ledger()+attribution()+operational()+nextsteps()+footer())

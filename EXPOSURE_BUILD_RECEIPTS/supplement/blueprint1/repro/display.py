"""Static tables. Read-only report builder. Preserve exact numerical projections in the ledger."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import render as r
from render import *
import note
areas=['L','R','A']
topics={'L':'LCM','R':'Ramanujan','A':'Short intervals'}
titles={'earliest':'Earliest integer ~N~','gain6':'Gain at ~10^6~','count6':'Multiplicity at ~10^6~','gain12':'Gain at ~10^{12}~','count12':'Multiplicity at ~10^{12}~','positive':'Positive ray','unit':'Unit ray','slope100':'Correction at ~100~','slope400':'Correction at ~400~','half':'Half-count ray','b100':'Count at ~100~','b400':'Count at ~400~','b4000':'Count at ~4000~'}
def value(key,x):
 return th(x) if key in ['half','unit','positive']else captext(x)
def header(nav):
 style=(base/'repro/style.css').read_text().replace('FONTDATA',font)
 return """<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta http-equiv="Content-Security-Policy" content="default-src 'none';style-src 'unsafe-inline';font-src data:; img-src data:"><title>What did IEANTN add to the PNT+ blueprint?</title><style>"""+style+'</style></head><body><!-- '+ofl+' --><header><div class="shell"><div class="kicker">Offline research experiment &nbsp; / &nbsp; December 2026</div><h1>What did IEANTN add to the PNT+ blueprint?</h1><p>Thirty-six fresh Astra researchers tested three connected mathematical questions. Everyone received the same blueprint, papers and local computation.</p></div></header><nav><div class="shell">'+''.join(link('#'+k,title)for k,title in nav)+'</div></nav><main class="shell">'
def design():
 v=load(base/'receipts/inputs.json')
 a=section('design','01 · Comparison','One shared library and two assignments')
 a+=para('Each pair shares the same hypotheses, mathematical questions, 80 frozen paper editions, and the '+link('https://alexkontorovich.github.io/PrimeNumberTheoremAnd/blueprint/','published PNT+ blueprint')+'. The offline copy retains all 93 PDF pages, 403 labelled statements and 567 dependency arrows. Removing 28 external URL actions left every page raster unchanged. The text and the static graph work offline. The graph maps every node back to a chapter.')
 a+=para('The explicit estimates and tertiary chapters come from the PNT+ Mertens and Erdős 392 modules. They supply 39 and 34 statement blocks, respectively, or 73 of 403. These are shared mathematical explanations, including printed constants and public names. This chapter count measures provenance in the blueprint. It does not measure logical equivalence to a percentage of IEANTN. No project proof source or compiled modules were mounted for NL.')
 a+=para('Full received the same input plus all 2,837 tracked files in '+link('https://github.com/teorth/IEANTN/tree/'+v['upstream'].split()[0],'upstream IEANTN')+', the owner’s 32,620-file extended library and a short guide distinguishing the two editions. No Git history, previous research answers or evaluator folders were mounted. Upstream and the extended library can use the same version label differently. The complete upstream core compiled twice offline. That check covered 378 modules, distinct from certifying all historical solutions or their external inputs.')
 a+=para('The selection rule kept all 35 previously screened common editions. One further hop through the PNT+ reference bibliography, upstream source references and the 35 transcripts added 45 arXiv editions. Full text and local MiniLM search covered the same 8,878 passages. Search requests used only the frozen index. No live paper service was available.')
 v['pdf']=next(s[3] for s in load(base/'receipts/upstream.json')if s[1]=='blueprint.pdf');v['full']=cfg['full']
 a+=more('Check versions and digests',table(['Object','Pin or SHA-256'],[[k,code(v[field].split()[0])]for k,field in [('PNT+ source reference','pnt'),('Published PDF before sanitization','pdf'),('Portable blueprint','blueprint'),('Passage index','index'),('All common files','common'),('Upstream code','upstream'),('Research extension','approved'),('Full input','full'),('Mathlib','mathlib')]])+para('The published PDF has an October 20 creation date. The source checkout is dated November 26. We pinned the published pages and graph directly. The checkout supplies provenance and bibliography. We make no assertion that recompiling that revision yields the published PDF.'))
 a+=para('The assignments differ in resource access and in the instruction to exploit it. The letter U denotes unconditional work. W assumes only '+mathml(r'\Re\rho\le 11/12')+' for every nontrivial zeta zero. R assumes RH. The stronger '+mathml(r'7/8')+' manuscript is in the common corpus. Results requiring that additional input are separated in U and W. A finite verification of RH up to a stated height can be used unconditionally within its scope.')
 a+=para('Each researcher received four equal rounds of 20 tool calls, including up to eight local searches per round. The target was 5,500 generated tokens a round. A checkpoint measures rounds spent. The token target was soft. The two prompts and four continuations are preserved verbatim in the bundle. Each person could run local and parallel computations, use Lean and build new programs.')
 a+=para('The experiment supplied 440 new or rechecked prime windows. For every real '+mathml(r'2^j\le z<2^{j+1}')+', a row gives the smallest integer width in parts per million ensuring at least the requested number of primes strictly after '+mathml('z')+'. The maximum ratio on a constant-count segment occurs at its left end. An integer cross-product sieve and a separate odd-only Python sieve agreed on every row and extremizing prime. No downstream bound was supplied.')
 return a+'</section>'
def questions():
 a=section('scope','02 · What counts','Three consequences of explicit prime estimates')
 a+=para(r'<b>LCM.</b> Write ~L_n=\operatorname{lcm}(1,\ldots,n)~ and let ~\sigma~ be the positive divisor sum. Find an early integer ~N~, large gain ~c~ and large multiplicity ~r~. Every integer ~n\ge N~ must have at least ~r~ distinct witnesses satisfying')
 a+=eq(r'0<m<L_n,\qquad n\left(\frac{\sigma(m)}{\sigma(L_n)}-1\right)>c.')
 a+=para(r'The gain column asks for one witness. The count column requires gain strictly above ~1/10~. At ~10^6~ and ~10^{12}~, both columns cover every later integer.')
 a+=para(r'<b>Ramanujan.</b> With ~\pi~ counting primes inclusively and ~t=\log x~, define')
 a+=eq(r'G(x)=\frac{ex}{t}\pi(x/e)-\pi(x)^2,\qquad Y(x)=\frac{t^6G(x)}{x^2}.')
 a+=para(r'Compare where ~Y>0~ and ~Y>1~ begin on an entire real ray. For the correction columns we compare the largest reported ~a>0~ giving ~Y>1+a/t~ for all ~t\ge 100~ or all ~t\ge 400~. An open limit means the guarantee holds at every smaller coefficient. We do not rank crossing functions by a few samples.')
 a+=para(r'<b>Short intervals.</b> Let ~t=\log z~. Minimize the start for half the main scale, ~b=1/2~, and maximize the following guarantee over all ~t\ge T~ with ~T=100,400,4000~.')
 a+=eq(r'\pi(z+z/t^4)-\pi(z)\ge b\,z/t^5.')
 a+=para('Each row compares only proved, directly supported projections. A dash marks missing evidence. A tie on one coordinate does not order two entire proofs. An earlier threshold, larger gain or additional witnesses may come at the expense of another coordinate. Only points weakly better in every specified direction and strictly better in at least one dominate. Full functional statements remain in the manuscripts.')
 return a+'</section>'
def bar(v):
 return '<span class="bar" aria-hidden="true">'+''.join(('<i class="'+k+'"></i>')*v[k]for k in ('NL','NLonly','equal','neither','Fullonly','Full'))+'</span>'
def directions(z):
 rows=[]
 for key,title in titles.items():
  v=z['paired'][key]
  rows.append([title,bar(v),str(v['NL']),str(v['equal']),str(v['Full']),str(v['NLonly']),str(v['Fullonly']),str(v['neither'])])
 return table(['Projection','Six pairs','NL','Tie','Full','NL only','Full only','Neither'],rows)
def details(z):
 s=''
 for group,cols in [('LCM',list(titles)[:5]),('Ramanujan',list(titles)[5:9]),('Intervals',list(titles)[9:])]:
  rows=[[ref(k)]+[value(f,z['values'][k][f])for f in cols]for k in z['values']]
  s+='<h4>'+group+'</h4>'+table(['Run']+[titles[f]for f in cols],rows)
 return s
def fronts(z):
 s=''
 for tag,name in [('constant','LCM triples'),('intervals','Interval constants at integer starts')]:
  s+='<h4>'+name+'</h4>'
  for key in ['joint','NL','full']:
   rows=[]
   for n,b,m,ks in z[tag][key]:
    rows.append([num(n),captext(b)]+([num(m)]if tag=='constant'else [])+[', '.join(ref(k)for k in ks)])
   s+=more({'joint':'Joint','NL':'NL','full':'Full'}[key]+f' · {len(rows)} nondominated points',table((['Start','Gain','Count']if tag=='constant'else ['Log start','Bound'])+['Submission'],rows)if rows else para('No eligible discrete points.'))
 return s
def scoreboard(summary):
 a=section('score','03 · Matched evidence','Where the mathematical comparison changed')
 a+=para('Solid colors compare two supported values. Stripes mark a guarantee on just one side. Gray indicates a tie or no supported projection. All six counts are printed. Results accumulate through the four checkpoints. The menus include early comparisons, individual values and the exact discrete frontiers.')
 import key as loss_key
 a+=loss_key.key(r)
 a+='<div class="legend"><b>NL</b><b>Full</b></div>'
 for u in 'UWR':
  f=summary[u]
  a+='<h3>'+names[u]+'</h3>'+directions(f[-1])
  a+=more('All final values by pair',details(f[-1]))+more('Inspect the final frontiers',fronts(f[-1]))
  for i,z in enumerate(f[:3],1):a+=more(f'{25*i}% · paired differences and values',directions(z)+details(z)+fronts(z))
 return a+'</section>'

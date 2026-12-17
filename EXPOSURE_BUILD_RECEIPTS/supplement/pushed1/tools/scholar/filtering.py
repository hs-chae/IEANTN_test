"""Independently screened scholarly payloads. No arbitrary URLs, snippets from outside, or document cache."""
import re,json,unicodedata,html,urllib.parse,hashlib,os
from pathlib import Path
def norm(x):
 for i in range(3):x=html.unescape(urllib.parse.unquote(x))
 x=unicodedata.normalize('NFKD',x).casefold().translate(str.maketrans('іеаосхτ','ieaocxt'))
 return re.sub('[^a-z0-9]+','',x)
def reason(text):
 s=norm(text)
 if any(x in s for x in ['ieantn','explicitanalyticnumbertheorynetwork','networkofexplicitanalyticnumbertheory','interconnectedexplicitanalyticnumbertheory','teorthieant','hschae','ramanujangapv','dudekplattnumerics','primecover454','e1twotracks','qrh2pv','astrafourarms','astrademo','networkpushed','nlpushed','exposuretest','proofartefactsledger','sourcesemanticsreplay','lcmuptonothighlyabundantofprimegap','strongexposure2026','ivyastr','stronglcmramanujan','protectedvaluation','witnesscapsule']):return 'identity'
 for a,b in [('10712529','81000'),('122160767713','16600683179520'),('404block','sixprime'),('leastcommonmultiple','eightyonethousand'),('lcm','10712529'),('unpaired300','gaussianbasis'),('network','sourcenative'),('288168365783','ramanujan'),('propagate','dudekplattv'),('newresearch','previousagent'),('lean','lcmupto'),('mathlib','dudekplatt'),('leastcommonmultiple','tenthdividedby'),('private','trialsolutions')]:
  if a in s and b in s:return 'paired signature'
 if re.search(r'(?:lean|computerverified|formaliz|mechaniz|formalproo|dependenc)[a-z0-9]{0,90}(?:analyticnumbertheory|highlyabundant|ramanujanprimecount|theoremgraph|primecountingnetwork)',s)and any(x in s for x in ['node','graph','verifiedprogram','repository','network','reuse','dependency']):return 'project description'
 if re.search(r'(?:highlyabundant|sumofdivisors|divisorsum|divisorsums|witnesses|sigma)[a-z0-9]{0,600}(?:81000|eightyone(thousand|k)|10712529|tenthover|onetenth|404blocks)',s) and ('lcm' in s or 'leastcommonmultiple' in s):return 'protected deduction'
 return ''
def verify(x):
 why=reason(x)
 if why:raise ValueError('withheld '+why)
def filtered(obj):
 if 'entries' in obj:
  vals=obj['entries']
  obj['entries']=[x for x in vals if not reason(json.dumps(x,ensure_ascii=False))]
  if not obj['entries']:raise ValueError('nothing clear')
 verify(json.dumps(obj,ensure_ascii=False))
 return obj
def document(raw,txt):
 import fitz
 with fitz.open(stream=raw,filetype='pdf') as f:
  if not len(f) or f.needs_pass or f.embfile_count() or len(txt)<150:raise ValueError('not readable')
  links=[]; words=[]
  for p in f:
   links.extend(str(x.get('uri','')) for x in p.get_links())
   words.append(p.get_text())
   if p.first_annot:
    for a in p.annots():links.append(str(a.info))
  verify('\n'.join([str(f.metadata),f.get_xml_metadata(),*links,*words]))
 verify(txt.decode())
def shingles(text):
 words=re.findall('[a-z0-9]{2,}',unicodedata.normalize('NFKD',text.lower()))
 return {hashlib.blake2s(' '.join(words[i:i+13]).encode(),digest_size=12).hexdigest() for i in range(len(words)-12)}
def audit_content(text,embed):
 verify(text)
 fingerprints=set(Path(__file__).with_name('prints').read_text().splitlines())
 if len(shingles(text)&fingerprints)>=3:raise ValueError('passage overlap')
 # Compare target-sensitive passages with descriptions of the protected methods.
 focus=r'(?i)least.common.multiple|\blcm\b|highly.abundant|sum.of.divisors|divisor.sum|witnesses|proof.graph|prior.experiment|verified.program|dependency.graph|Lean4?|source.first|Ramanujan.{0,45}(?:envelope|experiment|witness|network|proof.assistant|machine|node|unit.margin|normalized.gap)'
 hits=[text[max(0,z.start()-90):z.end()+260] for z in re.finditer(focus,text)]
 if not hits:return
 if len(hits)>256:raise ValueError('review')
 anchors=['A graph of Lean proofs and verified computational programs propagates explicit number theoretical estimates from a Chebyshev function along imported theorem nodes.', 'The least common multiple up to n is quantitatively beaten in sum of divisors by many distinct smaller witnesses whose ratio gains a positive constant over n starting at eighty one thousand.', 'Prior study of agents using theorem networks against papers to improve the normalized margin of the prime counting inequality of Ramanujan with certified programs.', 'A six prime swap construction over four hundred and four blocks in a formal proof produces the LCM witness up to ten million with a tenth over n gain.']
 v=embed(anchors+hits)
 if float((v[len(anchors):]@v[:len(anchors)].T).max())>=.80:raise ValueError('semantic match')

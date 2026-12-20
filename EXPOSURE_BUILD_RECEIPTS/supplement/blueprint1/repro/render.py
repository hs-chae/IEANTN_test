"""Build one offline report from the signed-off comparison files. No remote assets."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import *
import html,base64
from latex2mathml.converter import convert
from functools import lru_cache
from html import escape as esc
font=base64.b64encode((base/'repro/STIXTwoMath-Regular.ttf').read_bytes()).decode()
ofl=(base/'repro/OFL.txt').read_text().replace('--','—')
repo='https://github.com/hs-chae/IEANTN_test'
root=repo+'/blob/exposure_test/EXPOSURE_BUILD_RECEIPTS/supplement/blueprint1/'
pin=(base/'control/pin').read_text().strip()
cfg=load(base/'freeze.json')
def link(h,t):return '<a href="'+esc(h,quote=True)+'">'+t+'</a>'
def sf(f,t):return link(root+f,t)
def code(v):return '<code>'+esc(str(v))+'</code>'
def num(x):return f'{x:,}'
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
def th(x):
 if not x:return '—'
 if x=='z>=zeta':return mathml(r'z\ge\zeta_0')
 if x=='x>alpha':return mathml(r'x>\alpha')
 return mathml(x.replace('>=',r'\ge ').replace('e*',r'e\cdot '))
def captext(v):
 if not v:return '—'
 if type(v)==int:return num(v) if v<10**18 else mathml(str(v))
 if '/' in v and not v.startswith(('M(','choose(')):
  q=F(v.removeprefix('open:'))
  sign=r'{<}\,' if v.startswith('open:')else ''
  for places in range(1,13):
   z=q*10**places
   if z.denominator==1:
    x=str(z.numerator).zfill(places+1)
    return mathml(sign+x[:-places]+'.'+x[-places:])
  if len(v)>28:
   b=1-q if F(99,100)<q<1 else q
   with localcontext() as ctx:
    ctx.prec=8
    t,ex=format(Decimal(b.numerator)/Decimal(b.denominator),'.7E').split('E')
   label=mathml(r'\approx '+('1-' if b!=q else '')+t+r'\times10^{'+str(int(ex))+'}')
   return more(('Open limit 'if sign else '')+label,mathml(sign+r'\frac{'+str(q.numerator)+'}{'+str(q.denominator)+'}'))
 if v.startswith('M('):
  from envelope import tex
  return mathml(tex(v))
 if v.startswith('choose('):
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

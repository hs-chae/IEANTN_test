from pathlib import Path
import json,re,fitz,html,hashlib,subprocess as sp
src=Path('scratch/original'); out=Path('corpus/common/blueprint');out.mkdir(exist_ok=True)
def need(ok,msg):
 if not ok:raise ValueError(msg)
for _,f,s,h in json.loads(Path('receipts/upstream.json').read_bytes()):
 need(hashlib.sha256((src/f).read_bytes()).hexdigest()==h,f)
doc=fitz.open(src/'blueprint.pdf')
def visual(p):return hashlib.sha256(p.get_pixmap().samples).hexdigest()
before=[visual(p)for p in doc]
n=0
for p in doc:
 for a in p.get_links():
  if a['kind']==fitz.LINK_URI:p.delete_link(a);n+=1
doc.save(out/'blueprint.pdf',garbage=4,deflate=True,no_new_id=True)
after=fitz.open(out/'blueprint.pdf')
need(before==[visual(p)for p in after],'raster')
need(all(a['kind']in [fitz.LINK_GOTO,fitz.LINK_NAMED] for p in after for a in p.get_links()),'link')
need(not after.embfile_count() and not any(re.search('/(JavaScript|Launch|URI|EmbeddedFile|GoToR|SubmitForm|RichMedia)\\b',after.xref_object(i))for i in range(1,after.xref_length())),'pdf')
def txt(x):
 y=re.sub(r'<[^>]*>','',x)
 return '\n'.join(' '.join(s.split()) for s in html.unescape(y).splitlines() if s.strip())
stats={};ids={}
for f in sorted(src.glob('*.html')):
 if f.stem in ['index','dep_graph_document']:continue
 t=f.read_text().split('<div class="content">',1)[1].split('<!--main-text -->')[0]
 need(not re.search(r'<(iframe|object|script|img|embed)\b',t),f)
 stats[f.name]=[t.count('thmwrapper'),t.count('proof_wrapper'),t.count('class="lean_decl"')]
 for k in re.findall('class="[^"]+_thmwrapper[^"]*" id="([^"]+)"',t):ids[k]=f.stem
 t=re.sub(r'<div class="[^"]+_thmwrapper[^"]*" id="([^"]+)">',r'\n[\1]\n',t)
 (out/(f.stem+'.txt')).write_text(txt(t)+'\n')
g=(src/'dep_graph_document.html').read_text()
dot=g.split('.renderDot('+chr(96))[1].split(chr(96))[0]
need(not re.search(r'(?:URL|href|image|src)\s*=',dot,re.I),'graph')
(out/'graph.dot').write_text(dot+'\n')
(out/'legend.txt').write_text(txt(g.split('<dl class="legend">')[1].split('</dl>')[0])+'\n')
js="""import fs from 'node:fs'; import {instance} from './scratch/viz/node_modules/@viz-js/viz/lib/viz-standalone.js';"""
js="""const fs=require('fs');const {instance}=require('./scratch/viz/node_modules/@viz-js/viz');instance().then(v=>{let dot=fs.readFileSync('corpus/common/blueprint/graph.dot','utf8');for(let format of ['svg','json']){let t=v.renderString(dot,{format});fs.writeFileSync('scratch/diagram.'+format,t)}})"""
sp.run(['node','-e',js],check=True)
svg=Path('scratch/diagram.svg').read_text()
svg=svg[svg.index('<svg '):]
need(not re.search('<script|href=|<image|<foreign',svg,re.I),'SVG')
(out/'graph.svg').write_text(svg)
g=json.loads(Path('scratch/diagram.json').read_bytes())
nodes={v['_gvid']:v['name']for v in g['objects']}
(out/'nodes.tsv').write_text(''.join(k+'\t'+ids.get(k,'')+'\n' for k in sorted(nodes.values())))
(out/'edges.tsv').write_text(''.join(nodes[e['tail']]+'\t'+nodes[e['head']]+'\n' for e in g['edges']))
meta=dict(pages=len(before),raster_hashes=before,links_removed=n,chapter_counts=stats,nodes=len(nodes),edges=len(g['edges']),labels=len(ids),unmatched=sorted(set(nodes.values())-set(ids)),viz='3.17.0')
Path('receipts/blueprint.json').write_text(json.dumps(meta,indent=1)+'\n')
print(len(before),stats,len(nodes),len(g['edges']),len(ids),len(meta['unmatched']))

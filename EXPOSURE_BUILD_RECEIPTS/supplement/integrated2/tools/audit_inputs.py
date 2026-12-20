from match import *
import gzip,collections,re
from decimal import Decimal as F,getcontext
getcontext().prec=64
base=ROOT/'compute/network/full';books=ROOT/'corpus/common'
s=read(ROOT/'records/scan.json')
require({x[2] for x in s['hits']}=={'E1TwoTracks','IEANTN'},'unexpected marker')
for kind,p,k in s['hits']:
 if kind=='corpus/common':require(p in ['blueprint/explicit-chapter.txt','index/passages.json']and k=='IEANTN','public overlap')
 else:
  require(kind=='compute/network/full' and p.startswith('Additional/Witness/') and k=='E1TwoTracks','supplement')
  require(all('E1TwoTracks.TrackB'in line and ('open 'in line or 'E1TwoTracks.TrackB.Block'in line)for line in (base/p).read_text().splitlines()if k in line),'module tag '+p)
save(ROOT/'receipts/scan.json',s)
for p,ok,b,t in read(ROOT/'receipts/common.json'):
 require(hashfile(books/p)==b and hashfile((books/p).with_suffix('.txt'))==t and ok=='passed',p)
for a in ('NL','full'):
 x=read(ROOT/'private'/('check'+a)/'receipt.json')
 save(ROOT/'receipts'/('live-'+a+'.json'),{k:x[k]for k in ['status','model_requested','arm','export','papers','checks','cli','controller_sha256','gate_sha256','hook_sha256','sandbox_sha256','broker_sha256']})
m=read(ROOT/'receipts/inputs.json')
require(hashdir(books/'blueprint')==m['blueprint'] and hashdir(books/'index')==m['index'],'paper editions')
out={}
for root,name in [(base,'network'),(books,'common')]:
 rows=[[str(f.relative_to(root)),f.stat().st_mode&511,f.stat().st_size,hashfile(f)]for f in sorted(root.rglob('*'))if f.is_file()]
 (ROOT/'receipts'/(name+'.jsonl.gz')).write_bytes(gzip.compress(b''.join(json.dumps(line).encode()+b'\n' for line in rows),mtime=0))
 out[name]=hashdir(root);out[name+'Files']=len(rows)
require(sum(1 for f in (base/'upstream').rglob('*')if f.is_file())==2837,'upstream')
require(hashfile(ROOT/'compute/generic/lean/bin/clang')=='9fcd5fc4baeea9c449bcc9ca4b9db7714465107669498b0056a853f22f5f4def','compiler')
# Independent arithmetic cross-check of small discriminants and main preflight hypotheses.
# 3<pi<22/7, log2>.69, log14<2.64, loglog14<1. Derivative upper bound at 14.
require(F(14)*F('1.69')*7/44 > F('.875')+F('.137')*F('2.64')+F('.443')+F('1.588'),'N criterion')
require(F('1.69')*7/44 > (F('.137')+F('.443'))/14,'derivative')
require(11*8>7*12,'weak strip')
require(sp.check_output(['bash','tools/primitive.sh'])==(books/'input/dyadic.txt').read_bytes(),'psi rerun')
checks={'nu':'0x3ea54461706c938b','cover':'454 3299 90281','witness23':'404 blocks.csv','transport':'3cc0fd404ee3d945','fft':'7813568381279800','cuda':'all pairs checked','core':'378 built.jsonl','leanNu':'challenge_nu_asymp_e30_le'}
for k,v in checks.items():
 c=read(ROOT/'receipts'/f'smoke-{k}.json')
 require(c['exit']==0 and v in c['text'],k)
lean=read(ROOT/'compute/work/smokeleanNu/out/compiled.json')
require(len(lean['modules'])==31 and not any(p['admit_warning'] for p in lean['modules'].values()),'nu build')
save(ROOT/'receipts/nu-build.json',lean)
m['phase1_common']=m.pop('common')
save(ROOT/'receipts/INPUTS_MANIFEST.json',dict(parent='4520282a38469b735a585512d3fbd3c92f4b2bde',editions=m,**out,verified=True,toolchain=(ROOT/'receipts/image').read_text().strip(),extensions=['hs-chae/goldbach_pv pv_highperf 573836a6ee9f5f6966fea0839df0a06ca2a3ec0b','Author LCM component source capsules 2026-11-12 (file pins in network.jsonl.gz)'],method='tools/extend.py, prior network includes upstream and approved original-only experimental edition. No study checkout mounted.',provenance='CHALLENGES/*.txt, receipts/common.json, upstream.json, blueprint.json, versions.txt, tools/primitive.sh',utc=utc()))
print(out,collections.Counter(k for _,_,k in s['hits']))

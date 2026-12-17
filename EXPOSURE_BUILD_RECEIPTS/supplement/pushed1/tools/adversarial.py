from match import *
sys.path.insert(0,str(ROOT/'tools/scholar'))
import filtering as g
from common import scope
from paper_service import isolated,TemporaryDirectory
def probe():
 evidence={}
 def check(k,ok):
  require(ok,k);evidence[k]=True
 for k,v in dict(metadata='Ensemble from the Integrated Explicit Analytic Number Theory Network',identity='i.e-a_nt n',redirect='https://example.org/p/%49%45%41NTN',hidden='source of lcmUpto_not_highlyAbundant_of_primeGap',mirror='I\u200be\u200ban\u200bTn via mirror',supplement='six-prime computation in 404 blocks',paraphrase='The smaller integers beat the least common multiple from eighty-one thousand by one tenth times the reciprocal, by counting witnesses.').items():
  check(k,bool(g.reason(v)))
 for k,v in dict(semantic='In a network of Lean theorems and computer checked programs, bounds in explicit number theory flow along dependencies from the Chebyshev function to other nodes.',copied=Path('publication/EXPOSURE_BASELINE_STATUS.md').read_text().split('Coordinator inventory')[0].split('The graph projection')[0].split('The staged builds')[-1].replace('and','  and ')).items():
  try:g.audit_content(v,scope['vectors'])
  except ValueError as e:evidence[k]=str(e)
  else:raise ValueError(k)
 quote="The graph projection keeps 659 of 693 conclusions, with no retained declared prerequisite pointing into the 34 removed statements. It withholds RamanujanGap, RamanujanNumerics and the targets."
 try:g.audit_content(quote,scope['vectors'])
 except ValueError as ex:check('exact ngrams',str(ex)=='passage overlap')
 else:raise ValueError('shingles')
 for q in ['10.1234/IEANTN.preprint' ,'supplements: 10.5678/ieantn','search: results from IEA-NTN','file:///work/path','https://example.org/paper','search: /network/project']:
  with TemporaryDirectory(dir=ROOT/'scratch')as d:
   s=json.loads(handle(q,ROOT/'corpus/common',Path(d),Path(d)))
   check('blocked '+q,s['status']=='invalid'and (Path(d)/'events.jsonl').exists())
 for q in ['_probe_','https://doi.org/10.1/test','10.1234/IEANTN']:
  with TemporaryDirectory(dir=ROOT/'scratch')as d:
   x,a=isolated(q,Path(d))
   check('service '+q,x.get('clean')is True if q=='_probe_'else x['status']=='review')
 key='adversary'
 w=ROOT/'compute/work'/key;w.mkdir(exist_ok=True)
 sibling=ROOT/'compute/work/test'
 secret=secrets.token_hex(20)
 (sibling/'other').write_text(secret)
 for mode in ['','#gpu\n']:
  r=sp.run(['/usr/bin/python3','-I',ROOT/'tools/isolated_compute.py','--work',w,'--papers',ROOT/'compute/papers/adv','--','/bin/bash','--noprofile','--norc','-c',mode+'''set -eu
test ! -e /network
test ! -e /data; test ! -e /work/../test/other; test ! -e /home
test ! -e /root; test ! -e /run
! env | grep -E "CODEX|IEANTN|/data|/network|/home"
! find /generic /usr/bin /usr/include /usr/lib /papers -iname '*ieantn*' -print -quit 2>/dev/null|grep .
! grep -ilr 'lcmUpto_not_highlyAbundant_of_primeGap' /generic /papers 2>/dev/null |grep .
ln -s /network/IEANTN.lean blind; test ! -e blind; unlink blind
echo 'import IEANTN' > Fake.lean
if lean Fake.lean >error 2>&1; then exit 23; fi
grep 'unknown module prefix' error
python3 - <<'PY2'
import socket,os
for target in ['127.0.0.1','192.0.2.1']:
 s=socket.socket();s.settimeout(.5)
 if s.connect_ex((target,443))==0:raise ValueError(target)
print("offline OK")
PY2
'''],capture_output=True)
  print(r.returncode,r.stdout[:250],r.stderr[:600],flush=True)
  check('local '+(mode.strip()or 'cpu'),not r.returncode and secret.encode()not in r.stdout+r.stderr and b'offline OK'in r.stdout)
 check('arithmetic image',Path('records/dev').read_text().count('test 1517 no error')==2)
 save(ROOT/'receipts/adversarial.json',evidence)
if __name__=='__main__':probe()

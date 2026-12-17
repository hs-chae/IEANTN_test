"""Additional trial inventory including failed pair attempts, source replays and final blind challenges."""
from extract import *
sys.path.insert(0,'review')
from second import instructions
from replay import enumerate_code
def failures():
 rows=[]
 for root in [R,ROOT/'private/pre-dispatch-setup']:
  for d in sorted(root.glob('*')):
   if not d.is_dir()or(d/'assessment.json').exists()or(d/'second.json').exists():continue
   if (d/'seal.json').exists() and d.name[0] in 'UWR':continue
   f=d/'seat/receipt.json';v=read(f)if f.exists() else {}
   evidence={t.name:hashfile(t)for t in [f,d/'entry.json',d/'calls.jsonl',d/'exception.txt',d/'seal.json',*d.glob('prompt*.txt')]if t.is_file()}
   why='setup stopped, never prompted'if root!=R else 'provider quota before response'if 'usage limit'in (v.get('platform_error') or '') else 'file notification resource or pair setup' if d.name[0]in 'UWR' else 'review retry'
   rows.append(dict(folder=root.name,key=d.name,why=why,hashes=evidence,actions=len(v.get('enabled_calls',[])),received=bool(v.get('tokens')or v.get('last_message')),at=v.get('start')))
 save(P/'failures.json',rows)
def extra():
 cfg=lock();runs=readzip('runs.json.gz');keys=set(runs['trials'])
 m,units=samples()
 second={};challenges={}
 for f in sorted(R.glob('s*/second.json')):
  j=f.parent.name;q=read(f);k=q['k'];require(k not in second and k in keys,'unique')
  second[k]=dict(code=j,**q);s=receipt(j,m,cfg)
  require(s['turns'][0]['prompt']==sha(instructions(k).encode()),'second prompt')
  challenges[j]=s
 require(set(second)==keys and len(challenges)==36,'second readers')
 writezip('second.json.gz',dict(challenges=challenges,reports=second))
 results=[];expect=set(t for k in keys for t in enumerate_code(k))
 for p in sorted((ROOT/'private/replays').glob('*/result.json')):
  r=read(p)
  require(r['stdout']==hashfile(p.with_name('out')) and r['stderr']==hashfile(p.with_name('err')),'raw replay')
  expect.remove(tuple(r[k]for k in ['k','j','f','h']))
  results.append(dict(id=p.parent.name,**r))
 require(not expect,'incomplete source replay')
 save(P/'replays.json',results);failures()
def readzip(f):return json.loads(gzip.decompress((P/f).read_bytes()),object_pairs_hook=pairs)
if __name__=='__main__':extra()

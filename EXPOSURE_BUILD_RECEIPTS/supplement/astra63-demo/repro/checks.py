"""Additional rational comparisons and seat-to-evidence index."""
import json,sys,gzip
from fractions import Fraction as F
from math import factorial
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from analyze import base,sha,require,parse,load,analyze
def comparisons():
 t,m=3401,-166
 a=t*sum(F(x,(t-1)**i) for i,x in enumerate([206+m,311+5*m,272+10*m,126+10*m,24+5*m,m],1))
 b=sum(F(x,t**i)for i,x in enumerate([206+m,364,381,238,97,30,8]))
 require(F('39.85895')<a<F('39.85896')and b>F('40.10706'),'signed shift')
 def p(t,m):return sum(F(factorial(i),t**(i+1))for i in range(5))+F(m,t**6)
 def y(d):return t**5*p(t-1,m-d)-t**6*p(t,406+d)**2
 require(y(624)>F(1,5)>y(625)>y(851)>0>y(852),'strict brackets')
 u=F(21,20);r=1-F(1,360);a1=F('1.2762')
 original=(1-1/u)*(1+F(1,20))-a1/20
 corrected=1-1/u+(1-(F(1,20)/r+a1/r**2)/u)/18
 require(original<0 and corrected>F('0.0326'),'density')
 require(145-8*F(35,9)-19*F(1,3)==F(968,9),'critical sign')
 require((F('3.56445')+F('1.5119')+F('0.15645'))/20000<F('0.001'),'margin')
 return dict(shift=str(a),printed=str(b),endpoints={str(d):str(y(d))for d in [624,625,851,852]},density=[str(original),str(corrected)])
def index():
 sys.path[:0]=[str(base/'port'),str(base/'design')]
 from schedule import task
 from order import plan
 tasks,_=plan()
 doc=parse(gzip.decompress((base/'study/trials.json.gz').read_bytes()))
 matches={v['seat']for v in analyze(doc)['rows']}
 linked=load('study/consumer-builds.json')
 p={}
 for i,seat in enumerate(doc['sessions']):
  k=seat['key'];name=k.rsplit('-',1)[0];typed='typed'in seat
  prompt=tasks[name] if typed else task(name)
  require(sha(prompt.encode())==seat['prompt'],'prompt')
  p[k]=dict(matched=k in matches,task=name,prompt=prompt,artifacts='study/artifacts/'+k+'/',trial_index=i,
    readers=[v['identity']['key']for v in seat['review']],audit=('study/audits/'+k+'/' if typed else None),
    adapter=('consumers/'+k+'/' if k in linked else None))
 return dict(trials='study/trials.json.gz → sessions[trial_index]. Read events, tokens, review and either typed or replay, meter and python there.',
  maps='Use each seat ID in study/timeline.json and study/second.json. Use seat or reader ID for study/paper-log.json when a request was logged. Successful kernel replays are indexed by seat or repair in study/kernel.json.',seats=p)
if __name__=='__main__':
 i=index();v=comparisons()
 if sys.argv[1:]==['--emit']:print(json.dumps(i,indent=1,sort_keys=True,ensure_ascii=False))
 else:
  require(len(sys.argv)==1 and load('study/index.json')==i,'index')
  print(len(i['seats']),'submissions',json.dumps(v,sort_keys=True))

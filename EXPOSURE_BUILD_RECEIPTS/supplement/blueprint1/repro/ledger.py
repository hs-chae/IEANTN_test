from display import *
def objection(s):
 s=esc(s).replace('&lt;=','≤').replace('&gt;=','≥').replace('sqrt(','√(').replace('P_h','P<sub>h</sub>')
 s=re.sub(r'\^(\(-?[0-9/]+\)|-?[0-9]+|\.[0-9]+|j)',r'<sup>\1</sup>',s)
 need(not re.search(r'[\\^_$~]',s),'objection formatter')
 return '<p class="quiet">'+s+'</p>'
def ledger(summary,d):
 a=section('ledger','08 · Evidence by submission','All 144 checkpoints')
 a+=para('Choose a researcher and expand the checkpoint record. Tables show the cumulative supported projections at 25%, 50%, 75% and 100%. For the exact proof and source hashes, use the six-character label with the bundle reader. Each receipt identifies the sealed checkpoint, including its prompt, program hashes, tool returns and reported token consumption. Each row inherits the regime shown above it.')
 a+='<div class="index-links">'+''.join(ref(k)for k in sorted(d))+'</div>'
 reads=load(study/'readings.json');runs=load(study/'runs.json.gz')['trials']
 use=load(study/'uses.json')
 replay=load(study/'replays.json')
 c=load(study/'cost.json')['byAgent']
 need(set(reads)=={v['tag']for v in d.values()},'missing case')
 for k,v in sorted(d.items()):
  tag=v['tag'];review=reads[tag];m=c[k];g=use[k]
  a+='<article id="'+k+'"><h3>'+label(k)+' · '+code(tag)+'</h3>'+safepara(review)
  s=''
  for group,cols in [('LCM',list(titles)[:5]),('Ramanujan',list(titles)[5:9]),('Intervals',list(titles)[9:])]:
   rows=[[str(25*(i+1))+'%']+[value(f,t['values'][k][f])for f in cols]for i,t in enumerate(summary[k[0]])]
   s+='<h4>'+group+'</h4>'+table(['Effort']+[titles[f]for f in cols],rows)
  s+=para('The checkpoint descriptions preserve the readers’ assessments at the time. Gray text records specialist objections, including those later resolved or overruled. For the final decisions use the tables and the reasoned amendments in the packet.')
  for i in range(4):
   body=''
   for q in 'LRA':
    item=v[q]['rows'][i]
    body+='<h4>'+topics[q]+'</h4>'+safepara(item['frontier'])+objection(item['blocked'])
   s+=more(str((i+1)*25)+'% · arguments and objections',body)
  src=[]
  for t in runs[k]['turns']:
   src.append([str(t['j']),num(t['tokens']['outputTokens']),str(len(t['files'])),code(t['files'].get('Proof.md','See checkpoint')),code(t['receipt'])])
  s+=table(['Round','Cumulative output tokens','Files','Manuscript SHA-256','Receipt SHA-256'],src)
  s+=para('Read the record with '+code('python3 -IB repro/lookup.py '+tag+' 4 Proof.md')+'. Substitute a round from 1 to 4. Use '+code('list')+' for every text file and its hash, or '+code('decision')+' for all three subjects, including the readers’ objections. The latter can include rejected objections. Use the recorded decision and amendments for the scored values.')
  p=[t for t in replay if t['k']==k];ok=sum(t['code']==0 for t in p)
  s+=para(f'Observed {num(m["compute"])} local calls, {m["academic"]} index requests and {m["gpu"]} accelerator requests. Read events covered {num(g["papers/blueprint/"])} blueprint files and {num(g["network/"])} network files. Default entry points returned zero on {ok} of {len(p)} attempts. Supplemental commands have separate receipts.')
  s+=para('Submission seal '+code(runs[k]['hash'])+'.')
  a+=more('Inspect the four rounds and receipts',s)+'</article>'
 return a+'</section>'
def costtable(cost):
 rows=[]
 for category,label in [('generated','Generated tokens'),('input','Input incl. cache'),('cached','Cached input'),('uncached','Uncached input'),('compute','Local commands'),('failed','Nonzero returns'),('academic','Index requests'),('gpu','Accelerator requests'),('denied','Refused by quota'),('compactions','Compactions'),('wall','Wall seconds'),('shellSeconds','Command seconds'),('cpuProxy','Sampled CPU seconds'),('maxRSSProxy','Peak sampled MiB')]:
  def line(v):
   def c(s):return f'{s:,.1f}'if type(s)==float else num(s)
   return c(v[1])+' ('+c(v[0])+'–'+c(v[2])+')'
  rows.append([label]+[line(x)for x in cost['summary']['all'][category]])
 return table(['Per researcher','NL','Full','Full minus paired NL'],rows)

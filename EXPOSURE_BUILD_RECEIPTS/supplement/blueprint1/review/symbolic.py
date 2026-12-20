"""If all three A formats fail, retain the earliest structurally complete, sealed
assessment with symbolic interval values. No symbolic strings are scored by this
adapter. Mathematical reconciliation must explicitly order them or omit them.
"""
from judge import *
def convert(k):
 entry=sha(('reader-blue1-'+k+'A').encode())[:14]
 seq=[R/('j'+entry+'-'+str(i))for i in range(3)]
 if any((p/'assessment.json').exists()for p in seq):return
 ls=ROOT/'records/invalid.jsonl'
 if not ls.exists():return
 bad={x['attempt']for line in ls.read_bytes().splitlines() if (x:=json.loads(line))['k']==k and x['kind']=='A'}
 if bad!={0,1,2}:return
 for p in seq:
  try:
   raw=read(p/'seat/receipt.json')['last_message']
   z=clean(raw);copy=clean(raw)
   for t in copy['rows']:
    for n in ('b100','b400','b4000'):
     require(type(t[n]) is str,'review value');t[n]=''
    for triple in t['triples']:
     require(type(triple[1])is str,'commentary');triple[1]='1/2'
   parse(json.dumps(copy),'A')
  except Exception:continue
  files,edits=material(k)
  save(p/'assessment.json',dict(k=k,kind='A',edits=edits,files={f:sha(b) for f,b in files.items()},result=z,format_exception='symbolic, subject to explicit scoring decision'))
  print(utc(),entry,flush=True);return
def main():
 while True:
  for row in (ROOT/'records/blocks.jsonl').read_bytes().splitlines():
   b=json.loads(row)
   if all(b['ok']):
    for k in b['labels']:convert(k)
  if (ROOT/'records/judges-done.json').exists():break
  time.sleep(15)
if __name__=='__main__': main()

from collect import *
import importlib.util
sys.path.insert(0,str(pub/'repro'))
import analyze as an
def bundle():
 cfg=lock();cfg['tasks'].update(read(pub/'port/plan.json')['tasks'])
 rows=read(ROOT/'records/snapshot.json')
 blocks=lines(ROOT/'records/blocks.jsonl')
 failed=[k for v in blocks for k,x in zip(v['labels'],v['ok'])if not x]
 for v in rows:
  k=v['key']
  if k.startswith('L3'):
   p=ROOT/'receipts/port'/k
   a=read(p/'report.json');a.pop('dir',None)
   v['typed']=a
   if (p/'audit.log').exists():
    put(data/'audits'/k/'audit.log',(p/'audit.log').read_bytes())
    put(data/'audits'/k/'compile.log',(p/'compile.log').read_bytes())
  else:
   p=ROOT/'receipts/metered'/k
   v['meter']=read(p/'result.json')
   v['python']=read(ROOT/'receipts/numbers'/k/'result.json')
   for item in v['meter']:
    require(item.get('log')==hashfile(p/(item['name']+'.log')),'hash')
    if item['name'].endswith('.lean'):
     z=next(z for z in v['replay']if z['name']==item['name'])
     if item['rc']!=z['rc']:print('CHECK second build',k,z['name'])
    else:
     z=next(z for z in v['python']if z['name']==item['name'])
     if item['log']!=z['output']:print('CHECK stdout',k,z['name'])
  for rec in [v]+[x['identity']for x in v['review']]:
   for name in ['cpu','peakKiB','compilePrefixCpu']:rec['launcher_'+name]=rec.pop(name)
   for x in rec['events']:
    if 'cpu'in x:
     for name in ['cpu','rssKiB']:x['launcher_'+name]=x.pop(name)
 doc=dict(sessions=rows,blocks=blocks,interruptions=failed)
 out=an.analyze(doc)
 raw=json.dumps(doc,ensure_ascii=False,sort_keys=True,separators=(',',':')).encode()
 put(data/'trials.json.gz',gzip.compress(raw,mtime=0))
 put(data/'trials.sha256',(sha(raw)+'\n').encode())
 save(data/'results.json',out)
 print(len(out['rows']),len(out['partial']),out['threads'])
if __name__=='__main__':main();bundle()

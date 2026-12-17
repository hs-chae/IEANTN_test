from collect import *
sys.path.insert(0,str(pub/'repro'))
import rebuild as b
b.root=ROOT/'scratch/portable'
output=ROOT/'receipts/second'
output.mkdir(exist_ok=True)
def runone(row):
 k=row['key']
 if k.startswith('L3'):
  path=ROOT/'receipts/port'/k/'report.json'
  row['typed']=read(path)
 else:row['meter']=read(ROOT/'receipts/metered'/k/'result.json')
 z=b.build(row);save(output/(k+'.json'),dict(key=k,metrics=z,source=dict(row['files'])))
if __name__=='__main__':
 done=set()
 with concurrent.futures.ThreadPoolExecutor(5)as ex:
  works=[]
  while True:
   rows=read(ROOT/'records/snapshot.json')
   for row in sorted(rows,key=lambda x:x['key'][0:2]!='L3'):
    k=row['key']
    if k in done or(output/(k+'.json')).exists() or k.startswith('L3') and not (ROOT/'receipts/port'/k/'report.json').exists():continue
    done.add(k);works.append(ex.submit(runone,row))
   for f in works:
    if f.done():f.result()
   if (ROOT/'records/port-done.json').exists()and len(list(output.glob('*.json')))==len(rows)and len(rows)>=121:break
   time.sleep(12)

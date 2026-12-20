"""Attack the actual score CLI on disposable copies under normal, optimized, and twice optimized Python."""
from pathlib import Path
import tempfile,json,shutil,sys,subprocess as sp
root=Path(__file__).resolve().parents[1]
def test():
 with tempfile.TemporaryDirectory()as p:
  d=Path(p);(d/'repro').mkdir();(d/'study').mkdir()
  for f in ['analyze.py','verify.py','meter.py','counts.py','envelope.py']:shutil.copy2(root/'repro'/f,d/'repro'/f)
  for f in ['tools','design','receipts','control','freeze.json']:(d/f).symlink_to(root/f)
  for f in (root/'study').iterdir():
   if f.name!='verdicts.json':(d/'study'/f.name).symlink_to(f)
  original=(root/'study/verdicts.json').read_text()
  def run(contents,ok):
   (d/'study/verdicts.json').write_text(contents)
   for flags in [[],['-O'],['-OO']]:
    r=sp.run([sys.executable,'-IB',*flags,d/'repro/analyze.py'],cwd=d,capture_output=True)
    if (r.returncode==0)!=ok:raise ValueError(r.stderr[-490:])
  run(original,True)
  for j in range(13):
   v=json.loads(original);key=sorted(v)[0];l=v[key]['L']['rows'];r=v[key]['R']['rows']
   if j==0:del v[key]
   if j==1:l.pop()
   if j==2:l[0]['ray']=1
   if j==3:r[0]['first']='x>NaN'
   if j==4:l[0]['triples']=[[1,'123',0]]
   if j==5:r[1]['j']=0
   if j==6:r[0]['quant']=None
   if j==7:l[2]['triples']=[[1,'1/0',1]]
   if j==10:v[key]['A']['rows'][0]['b400']='1/0'
   if j==11:v[key]['A']['rows'][1]['half']='t>=0'
   if j==12:v[key]['A']['rows'][1]['b100']='2'
   raw=json.dumps(v)
   if j==8:raw='{"dup":1,"dup":2,'+raw[1:]
   if j==9:raw=raw[:-1]+',"undefined":NaN}'
   run(raw,False)
 print('39 rejections, three clean baselines')
if __name__=='__main__':test()

from match import *
from watch import Watch
with __import__('tempfile').TemporaryDirectory(dir=ROOT) as tmp:
 d=Path(tmp)
 for arm in ('NL','prose','formal','full','noL','noR','flat'):
  k='pilot'+arm
  w=ROOT/'compute/work'/k;p=ROOT/'compute/papers'/k
  w.mkdir();p.mkdir()
  trees=[];a=[]
  if arm!='NL':
   n=ROOT/'compute/network'/arm
   trees.append((n,'network'));a+=['--network-input',str(n)]
  watch=Watch(trees)
  cmd=['/usr/bin/python3','-I',ROOT/'tools/isolated_compute.py','--work',w,'--papers',p,*a,'--','/bin/bash','-c','test ! -e /network' if arm=='NL' else 'head -c 1 /network/GUIDE.md']
  r=sp.run(cmd,capture_output=True)
  events=watch.drain();watch.close();print(arm,r.returncode,events)
  require(r.returncode==0 and not events['overflow'] and events['accesses']==([] if arm=='NL' else ['network/GUIDE.md']),'pilot')

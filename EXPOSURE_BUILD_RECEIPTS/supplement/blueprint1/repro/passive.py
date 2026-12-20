"""Passive sample of sandbox subtree user and system ticks and simultaneous resident pages. No researcher data collected."""
import os,time,json,re
from pathlib import Path
root=Path(__file__).resolve().parent
uid=os.getuid()
ticks=os.sysconf('SC_CLK_TCK'); pages=os.sysconf('SC_PAGE_SIZE')
out=open('records/passive.jsonl','a',buffering=1)
def emit(x):out.write(json.dumps(x)+'\n')
emit(dict(start=time.time(),ticks=ticks,pages=pages))
def stats(pid):
 v=Path('/proc',pid,'stat').read_bytes().rsplit(b') ',1)[1].split()
 return int(v[19]),int(v[11])+int(v[12]),int(v[13])+int(v[14]),int(v[21])
def measure(pid,vis):
 if pid in vis:return 0,0,0
 vis.add(pid)
 try:
  start,cpu,child,rss=stats(pid)
  count=1
  for f in Path('/proc',pid,'task').glob('*/children'):
   try:kids=f.read_text().split()
   except OSError:continue
   for k in kids:
    a,b,c=measure(k,vis);cpu+=a;rss+=b;count+=c
  return cpu+child,rss,count
 except (OSError,IndexError,ValueError):return 0,0,0
while not Path('records/stop-meter').exists():
 t=time.time()
 for z in os.scandir('/proc'):
  if not z.name.isdecimal():continue
  try:
   if z.stat().st_uid!=uid or Path(z.path,'comm').read_text().strip()!='time':continue
   cmd=Path(z.path,'cmdline').read_bytes().split(b'\0')
   if cmd[1:2]!=[b'-o']:continue
   f=Path(os.fsdecode(cmd[2]))
   if not f.is_relative_to(root/'private/runs')or not re.fullmatch('acct[0-9]+',f.name):continue
   cpu,rss,n=measure(z.name,set())
   emit([round(time.time(),3),f.parent.name,int(f.name[4:]),cpu,rss,n])
  except (OSError,ValueError,IndexError):continue
 time.sleep(max(.01,.15-(time.time()-t)))

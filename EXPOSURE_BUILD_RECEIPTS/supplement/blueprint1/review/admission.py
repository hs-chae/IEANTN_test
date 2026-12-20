"""Schedule only referees. Preserve all scientific inputs, isolate judgments and leave room for research tracing."""
import os,time,threading,collections,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from judge import *
from collections import Counter
mutex=threading.Lock()
def instances():
 total=0
 for d in os.scandir('/proc'):
  try:
   if not d.name.isdigit() or d.stat().st_uid!=os.getuid():continue
   for fd in os.scandir(d.path+'/fd'):
    try:total+=os.readlink(fd.path)=='anon_inode:inotify'
    except OSError:continue
  except OSError:pass
 return total
def admit():
 with mutex:
  while True:
   avail=int(Path('/proc/sys/fs/inotify/max_user_instances').read_text())-instances()
   stop=(ROOT/'records/research-done.json').exists()
   if avail>=(8 if stop else 12):
    log(ROOT/'records/admission.jsonl',dict(utc=utc(),available=avail,finished=stop))
    time.sleep(1.3);return
   time.sleep(6)
def main():
 cfg=lock()
 todo={};slots=queue.Queue()
 for g in [*range(18,26),*range(18,26)]:slots.put(g)
 def take(k,kind):
  if any((R/name/'assessment.json').is_file()for name in ['j'+sha(('reader-blue1-'+k+kind).encode())[:14]+'-'+str(i) for i in range(3)]):return
  s=slots.get()
  try:admit();assess(k,kind,s,cfg)
  finally:slots.put(s)
 with concurrent.futures.ThreadPoolExecutor(16)as ex:
  while True:
   if not(ROOT/'records/blocks.jsonl').exists():time.sleep(4);continue
   for b in map(json.loads,(ROOT/'records/blocks.jsonl').read_bytes().splitlines()):
    if not all(b['ok']):continue
    for key in sorted([(u,t)for u in b['labels']for t in 'LRA'],key=lambda key:sha(str(key).encode())):
     if key not in todo:todo[key]=ex.submit(take,*key)
   for f in todo.values():
    if f.done():f.result()
   if (ROOT/'records/research-done.json').is_file()and all(f.done()for f in todo.values()):break
   time.sleep(5)
 save(ROOT/'records/judges-done.json',dict(n=len(todo),at=utc()))
if __name__=='__main__':main()

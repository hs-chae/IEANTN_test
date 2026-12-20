"""One passive access monitor. All watched directories are unique per participant."""
import os,threading,select,struct,ctypes
from pathlib import Path
lib=ctypes.CDLL(None,use_errno=True)
lock=threading.RLock()
fd=None
owners={}
def read():
 while True:
  try:b=os.read(fd,2**20)
  except BlockingIOError:break
  i=0
  while i<len(b):
   k,mask,c,n=struct.unpack_from('iIII',b,i);i+=16
   f=b[i:i+n].split(b'\0')[0].decode(errors='replace');i+=n
   if mask&16384:
    for one in set(v[0]for v in owners.values()):one.lost=True
   if k in owners and f and not mask&0x40000000:
    dest,d=owners[k]
    dest.ready.add(os.path.normpath(d+'/'+f))
def monitor():
 while True:
  if select.select([fd],[],[],.2)[0]:
   with lock:read()
class Watch:
 def __init__(self,roots):
  global fd
  self.ready=set();self.lost=False;self.keys=[]
  with lock:
   if fd is None:
    fd=lib.inotify_init1(os.O_CLOEXEC|os.O_NONBLOCK)
    if fd<0:raise OSError(ctypes.get_errno(),'init')
    threading.Thread(target=monitor,daemon=True).start()
  for root,name in roots:
   for p,dirs,files in os.walk(root):
    with lock:
     k=lib.inotify_add_watch(fd,os.fsencode(p),1)
     if k<0 or k in owners:raise OSError(ctypes.get_errno(),'duplicate or missing monitor')
     owners[k]=(self,name+'/'+str(Path(p).relative_to(root)));self.keys.append(k)
 def drain(self):
  with lock:
   read();result=dict(accesses=sorted(self.ready),overflow=self.lost)
   self.ready.clear();self.lost=False
   return result
 def close(self):
  with lock:
   for k in self.keys:
    del owners[k]
    if lib.inotify_rm_watch(fd,k)<0:raise OSError(ctypes.get_errno(),'close')
